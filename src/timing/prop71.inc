// NLDM timing graph over all instantiated nets. Clocks are ideal, related
// and in phase. SRAM falling-edge launch is offset by half a period.
// Latch data checks use the closing edge. No time borrowing is assumed.
struct SDC77 {
    double period = 20, setup = .2, hold = .05;
    float clk = .1, slew = .1, load = .02, inmin = 0, inmax = 2;
    double outmin = 0, outmax = 2, maxtrans = 1e9, maxcap = 1e9, maxfan = 1e9;
    map<string, map<string, double>> port77;
    double pin(const string &id, const string &k, double def) const {
        if (port77.empty())
            return def;
        auto p = port77.find(id);
        if (p == port77.end())
            return def;
        auto q = p->second.find(k);
        return q == p->second.end() ? def : q->second;
    }
    SDC77() {
        if (auto p = getenv("LS77_TIMING")) {
            ifstream f(p);
            if (!(f >> period >> setup >> hold >> clk >> slew >> load >> inmin >> inmax >> outmin >>
                  outmax >> maxtrans >> maxcap >> maxfan) ||
                period <= 0)
                throw runtime_error("invalid timing.params");
            string n, k;
            double x;
            while (f >> n) {
                if (!(f >> k >> x) || !port77[n].emplace(k, x).second)
                    throw runtime_error("bad pin constraint " + n);
            }
        }
    }
};
static SDC77 cfg77;
struct Signal {
    float cap[2] = {}, lim = 1e6f;
    float late[2] = {-1e15f, -1e15f}, early[2] = {1e15f, 1e15f}, slew[2] = {},
          minSlew[2] = {1e15f, 1e15f};
    int prior[2] = {}, fast[2] = {};
    unsigned char state = 0;
};
struct Summary {
    long long checked = 0, negative = 0, inactive = 0;
    double wns = 1e12, tns = 0;
    int start = 0, edge = 0, cell = -1, pin = -1;
    void add(double slack, int net, int e, int i, int p) {
        if (slack > 1e12) {
            inactive++;
            return;
        }
        checked++;
        if (slack < 0) {
            negative++;
            tns += slack;
        }
        if (slack < wns) {
            wns = slack;
            start = net;
            edge = e;
            cell = i;
            pin = p;
        }
    }
};
struct Engine {
    double period = cfg77.period;
    Graph &g;
    vector<Signal> s;
    V driver;
    long long caps = 0, slews = 0, cycles = 0, missing = 0, tableMiss = 0, missingArcs = 0,
              macros = 0, floating = 0, constant = 0, clocks = 0, logic = 0, seq = 0, clockOnly = 0;
    long long endpoints[5] = {};
    vector<unsigned char> clkLoad, dataLoad;
    vector<long long> counts;
    double area = 0;
    float maxload = 0, maxslew = 0;
    vector<Summary> byBlock;
    Summary su, ho, macsu, macho, rec, rem, io, ioh;
    ofstream elec, path, summary;
    map<int, string> pi;
    map<pair<string, string>, int> hist;
    string prefix71;
    Engine(Graph &g, string name)
        : g(g), s(g.n), driver(g.n, -1), clkLoad(g.n), dataLoad(g.n), counts(g.lib.cells.size()),
          elec(name + ".electrical.csv"), path(name + ".paths.txt"), summary(name + ".summary") {
        prefix71 = name;
        elec << "net,cap_limit,load,slew_limit,slew,cap_fail,slew_fail,driver\n";
    }
    long long fanViolation = 0;
    void prepare() {
        V fan;
        vector<double> fanLimit;
        if (cfg77.maxfan < 1e9 || g.lib.hasFanout) {
            fan.resize(g.n);
            fanLimit.resize(g.n, cfg77.maxfan);
        }
        s[0].state = s[1].state = 2;
        if (!cfg77.port77.empty()) {
            map<string, bool> dir;
            for (auto &[id, key] : g.inputs)
                dir[key] = true;
            for (auto &[id, key] : g.outputs)
                dir[key] = false;
            for (auto &[key, m] : cfg77.port77)
                for (auto &[k, x] : m) {
                    bool inp = k == "input_slew" || k == "in_max" || k == "in_min";
                    if (!dir.count(key) || dir.at(key) != inp)
                        throw runtime_error("unknown/wrong-direction constrained port " + key);
                }
        }
        for (auto &[id, key] : g.inputs) {
            auto &z = s[id];
            z.state = 2;
            pi[id] = key;
            for (int i : {0, 1}) {
                z.late[i] = cfg77.pin(key, "in_max", cfg77.inmax);
                z.early[i] = cfg77.pin(key, "in_min", cfg77.inmin);
                z.slew[i] = z.minSlew[i] = cfg77.pin(key, "input_slew", cfg77.slew);
            }
        }
        for (auto &[id, key] : g.outputs)
            if (id >= 2) {
                dataLoad[id] = 1;
                for (auto &a : s[id].cap)
                    a += cfg77.pin(key, "load", cfg77.load);
            }
        for (int k = 0; k < int(g.cells.size()); k++) {
            auto &a = g.cells[k];
            auto &c = g.lib.cells[a.kind];
            auto w = &g.pins[a.start];
            counts[a.kind]++;
            area += c.area;
            if (c.kind == 2)
                macros++;
            else if (c.kind && c.kind != 4)
                seq++;
            else
                logic++;
            for (auto &p : c.p) {
                bool clock = c.kind && (p.name == "CLK" || p.name == "clk0" || p.name == "clk1" ||
                                        (p.name == "GATE" && c.kind != 4));
                for (int j = p.off; j < p.off + p.width; j++) {
                    int x = w[j];
                    if (x < 2)
                        continue;
                    auto &z = s[x];
                    if (p.out) {
                        if (driver[x] != -1 || z.state)
                            throw runtime_error("multiple drivers " + g.name(k));
                        driver[x] = k;
                        z.lim = min(z.lim, p.trans);
                        if (!fan.empty())
                            fanLimit[x] = min(fanLimit[x], p.maxFanout);
                    } else {
                        if (!fan.empty())
                            ++fan[x];
                        if (clock) {
                            clkLoad[x] = 1;
                            clocks++;
                        } else
                            dataLoad[x] = 1;
                        z.lim = min(z.lim, p.trans);
                        for (int i : {0, 1})
                            z.cap[i] += p.cap[i];
                    }
                }
            }
        }
        for (size_t x = 2; x < fan.size(); x++)
            if (fan[x] > fanLimit[x])
                ++fanViolation;
        for (int x = 2; x < g.n; x++)
            if ((dataLoad[x] || clkLoad[x]) && driver[x] == -1 && !s[x].state) {
                if (missing++ < 10)
                    cerr << "undriven " << x << endl;
            }
        if (missing)
            throw runtime_error("undriven nets");
    }
    void checkElectrical(int x, float limit) {
        auto &z = s[x];
        float cap = max(z.cap[0], z.cap[1]), sl = max(z.slew[0], z.slew[1]);
        bool cv = cap > min(double(limit), cfg77.maxcap) + 1e-6,
             sv = sl > min(double(z.lim), cfg77.maxtrans) + 1e-6;
        if (clkLoad[x] && !dataLoad[x])
            clockOnly++;
        maxload = max(maxload, cap);
        maxslew = max(maxslew, sl);
        if (cv || sv) {
            caps += cv;
            slews += sv;
            int i = driver[x];
            auto &a = g.cells[i];
            hist[{g.paths[a.parent].type, g.lib.cells[a.kind].name}]++;
            if (caps + slews < 100000)
                elec << x << "," << limit << "," << cap << "," << z.lim << "," << sl << "," << cv
                     << "," << sv << "," << g.name(i) << "\n";
        }
    }
    void propagate(int x) {
        auto &z = s[x];
        if (z.state == 2)
            return;
        int k = driver[x];
        if (k < 0)
            throw runtime_error("floating driver");
        if (z.state == 1) {
            if (cycles++ < 10)
                cerr << "loop " << g.name(k) << endl;
            return;
        }
        z.state = 1;
        auto &inst = g.cells[k];
        auto &c = g.lib.cells[inst.kind];
        auto w = &g.pins[inst.start];
        if (!c.kind)
            for (auto &p : c.p)
                if (!p.out)
                    propagate(w[p.off]);
        float limit = 1e6;
        bool modeled = false;
        for (auto &a : c.arcs) {
            if (a.type >= 2)
                continue;
            auto &out = c.p[a.pin];
            int idx = out.off;
            if (find(w + idx, w + idx + out.width, x) == w + idx + out.width)
                continue;
            int u = w[c.p[a.rel].off];
            auto &e = s[u];
            limit = out.limit;
            bool start = c.kind != 0;
            modeled = true;
            if (!start && u < 2)
                continue;
            for (int o : {0, 1}) {
                auto &f = a.t[o], &tr = a.t[2 + o];
                if (!f.h || !tr.h)
                    continue;
                int b = start ? 0 : (a.sense == 1 ? o : a.sense == -1 ? 1 - o : 0);
                int end = !start && a.sense == 0 ? 1 : b;
                for (int i = b; i <= end; i++) {
                    float slew = start ? cfg77.clk : e.slew[i], load = z.cap[o];
                    float launch = (c.kind == 2 || c.kind == 3) ? period / 2 : 0;
                    float hi = start ? launch : e.late[i], lo = start ? launch : e.early[i];
                    if (hi < -1e12f)
                        continue;
                    if (slew > f.x.back() || load > f.y.back() || slew < f.x.front() ||
                        load < f.y.front())
                        tableMiss++;
                    float d = f(slew, load), t = tr(slew, load);
                    if (hi + d > z.late[o]) {
                        z.late[o] = hi + d;
                        z.prior[o] = start ? 0 : 2 * u + i;
                    }
                    float fastSlew = start ? cfg77.clk : e.minSlew[i];
                    float minDelay = fastSlew == slew ? d : f(fastSlew, load);
                    float fastTransition = fastSlew == slew ? t : tr(fastSlew, load);
                    if (lo + minDelay < z.early[o]) {
                        z.early[o] = lo + minDelay;
                        z.fast[o] = start ? 0 : 2 * u + i;
                    }
                    z.minSlew[o] = min(z.minSlew[o], max(0.f, fastTransition));
                    z.slew[o] = max(z.slew[o], t);
                }
            }
        }
        if (!modeled)
            missingArcs++;
        if (z.late[0] < -1e12f && z.late[1] < -1e12f)
            constant++;
        z.state = 2;
        checkElectrical(x, limit);
    }
    map<pair<string, string>, Summary> subtype;
    void checks() {
        byBlock.resize(g.paths.size());
        for (int k = 0; k < int(g.cells.size()); k++) {
            auto &inst = g.cells[k];
            auto &c = g.lib.cells[inst.kind];
            if (!c.kind)
                continue;
            auto w = &g.pins[inst.start];
            for (auto &a : c.arcs) {
                if (a.type < 2)
                    continue;
                auto &p = c.p[a.pin];
                bool hold = a.type == 3;
                bool async = p.name == "RESET_B" || p.name == "SET_B";
                for (int j = p.off; j < p.off + p.width; j++) {
                    int x = w[j];
                    auto &z = s[x];
                    double slack = 1e15;
                    int edge = 0;
                    for (int i : {0, 1}) {
                        if (!a.t[i].h || z.late[i] < -1e12f)
                            continue;
                        float setup = a.t[i](cfg77.clk, hold ? z.minSlew[i] : z.slew[i]);
                        double val = hold ? z.early[i] - cfg77.hold - setup
                                          : period - cfg77.setup - z.late[i] - setup;
                        if (val < slack) {
                            slack = val;
                            edge = i;
                        }
                    }
                    if (!hold)
                        endpoints[c.kind]++;
                    if (async)
                        (hold ? rem : rec).add(slack, x, edge, k, a.pin);
                    else {
                        if (!hold)
                            byBlock[inst.parent].add(slack, x, edge, k, a.pin);
                        if (!hold)
                            subtype[{g.paths[inst.parent].type, p.name}].add(slack, x, edge, k,
                                                                             a.pin);
                        (hold ? ho : su).add(slack, x, edge, k, a.pin);
                        if (c.kind == 2)
                            (hold ? macho : macsu).add(slack, x, edge, k, a.pin);
                    }
                }
            }
        }
        for (auto &[x, key] : g.outputs) {
            auto &z = s[x];
            int i = z.late[0] > z.late[1] ? 0 : 1, j = z.early[0] < z.early[1] ? 0 : 1;
            io.add(period - cfg77.setup - cfg77.pin(key, "out_max", cfg77.outmax) - z.late[i], x, i,
                   -1, -1);
            ioh.add(z.early[j] - cfg77.hold + cfg77.pin(key, "out_min", cfg77.outmin), x, j, -1,
                    -1);
            su.add(period - cfg77.setup - cfg77.pin(key, "out_max", cfg77.outmax) - z.late[i], x, i,
                   -1, -1);
            ho.add(z.early[j] - cfg77.hold + cfg77.pin(key, "out_min", cfg77.outmin), x, j, -1, -1);
        }
    }
    void report(string name, Summary &m, bool early) {
        summary << name << " " << m.checked << " " << m.inactive << " " << m.negative << " "
                << fixed << setprecision(6) << m.wns << " " << m.tns << "\n";
        path << "\n" << name << " slack " << m.wns << " ns, endpoint ";
        if (m.cell >= 0)
            path << g.name(m.cell) << "." << g.lib.cells[g.cells[m.cell].kind].p[m.pin].name;
        else
            for (auto &[id, key] : g.outputs)
                if (id == m.start) {
                    path << key;
                    break;
                }
        path << "\n";
        int j = m.start * 2 + m.edge;
        for (int i = 0; j > 1 && i < 20000; i++) {
            auto &z = s[j / 2];
            int b = j % 2;
            path << j / 2 << " " << (b ? "fall" : "rise") << " arrival "
                 << (early ? z.early[b] : z.late[b]) << " slew "
                 << (early ? z.minSlew[b] : z.slew[b]) << " load " << z.cap[b] << " "
                 << (driver[j / 2] < 0 ? pi[j / 2] : g.name(driver[j / 2])) << "\n";
            j = early ? z.fast[b] : z.prior[b];
        }
    }
    void run(string corner) {
        if (const char *p = getenv("LS70_PERIOD_NS")) {
            size_t i = 0;
            period = stod(p, &i);
            if (!isfinite(period) || period <= 0 || p[i])
                throw runtime_error("bad LS70_PERIOD_NS");
        }
        summary << "period_ns " << period << "\n";
        prepare();
        cerr << "prepared " << g.cells.size() << " cells\n";
        for (int i = 2; i < g.n; i++)
            if (driver[i] >= 0)
                propagate(i);
        cerr << "propagated " << cycles << " loops\n";
        checks();
        summary << "corner " << corner << "\nlogic " << logic << "\nseq " << seq << "\nmacros "
                << macros << "\narea " << setprecision(15) << area << "\nblocks " << g.paths.size()
                << "\nports " << g.inputs.size() << " " << g.outputs.size() << "\nclock_pins "
                << clocks << "\nclock_only_nets " << clockOnly << "\ncycles " << cycles
                << "\nmissing " << missing << "\nmissing_arcs " << missingArcs << "\nno_launch "
                << constant << "\nextrapolations " << tableMiss << "\nmax_load " << maxload
                << "\nmax_slew " << maxslew << "\ncap " << caps << "\nslew " << slews << "\n";
        summary << "# check active inactive failing worst_ns total_negative_ns\n";
        report("setup", su, false);
        report("hold", ho, true);
        report("ram_setup", macsu, false);
        report("ram_hold", macho, true);
        report("output_setup", io, false);
        report("output_hold", ioh, true);
        report("recovery", rec, false);
        report("removal", rem, true);
        for (auto &[key, n] : hist)
            summary << "electrical " << key.first << " " << key.second << " " << n << "\n";
        for (int i = 0; i < int(counts.size()); i++)
            if (counts[i])
                summary << "count " << g.lib.cells[i].name << " " << counts[i] << "\n";
        vector<int> ix;
        for (int j = 0; j < int(byBlock.size()); j++)
            if (byBlock[j].checked)
                ix.push_back(j);
        sort(ix.begin(), ix.end(),
             [&](int a, int b) { return tie(byBlock[a].wns, a) < tie(byBlock[b].wns, b); });
        ofstream rows(prefix71 + ".blocks.csv");
        rows << "module,path,wns_ns,tns_ns,fail,active,endpoint\n";
        for (int j : ix) {
            const auto &r = byBlock[j];
            rows << g.paths[j].type << "," << g.path(j) << "," << fixed << setprecision(6) << r.wns
                 << "," << r.tns << "," << r.negative << "," << r.checked << "," << g.name(r.cell)
                 << "\n";
        }
        summary << "icg_checks " << endpoints[4] << "\nfanout " << fanViolation << "\n";
        ofstream sub(prefix71 + ".pins.csv");
        sub << "module,pin,active,inactive,fail,wns_ns,tns_ns\n" << fixed << setprecision(8);
        path << fixed << setprecision(8);
        for (auto &[keys, r] : subtype) {
            if (getenv("LS77_CRITICAL") && r.checked && r.wns < 0)
                report("critical." + keys.first + "." + keys.second, r, false);
            auto &[mod, pin] = keys;
            sub << mod << "," << pin << "," << r.checked << "," << r.inactive << "," << r.negative
                << ",";
            if (r.checked)
                sub << r.wns;
            sub << "," << r.tns << "\n";
        }
        summary.flush();
        if (missingArcs || cycles)
            throw runtime_error("incomplete propagation");
    }
};
void analyze(Graph &g, string corner, string out) {
    Engine e(g, out);
    e.run(corner);
}
