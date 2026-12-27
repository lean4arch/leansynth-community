// Persistent adapter to the native timing engine. One graph, reversible edits.
// A control message names a cell by ordinal in the flat structural netlist.
#define main lean_sta_cli_main
#include "timing/sta71.cpp"
#undef main

int main(int argc, char **argv) try {
    ck(argc >= 5, "usage: polish80 CACHE NETLIST TOP LOAD_PF [CORNER ...]");
    string dir = argv[1], file = argv[2], top = argv[3];
    cfg77.load = stof(argv[4]);
    vector<string> names(argv + 5, argv + argc);
    if (names.empty())
        names = {"ss", "tt", "ff"};
    vector<Library> lib(names.size());
    Graph g;
    int n = 0;
    for (const string &corner : names) {
        auto &l = lib[n++];
        l.read(dir + "/" + corner + ".libdata");
        ck(l.ids == lib[0].ids, "corner cell sets differ");
        for (auto &[key, id] : l.ids) {
            auto &a = l.cells[id], &b = lib[0].cells[id];
            ck(!a.kind && a.width == b.width && a.at == b.at, "incompatible library");
            for (size_t j = 0; j < a.p.size(); j++)
                ck(a.p[j].out == b.p[j].out && a.p[j].width == 1, "pin shape");
        }
    }
    swap(g.lib, lib[0]);
    g.build(file, top);
    ck(g.paths.size() == 1, "expected flat combinational block");
    swap(g.lib, lib[0]);
    cout << "ready " << g.cells.size() << endl;
    int count, corners;
    while (cin >> corners >> count) {
        ck(corners == 1 || corners == n, "corners");
        if (count < 0) {
            // Once the search ends, independently parse each serialized finalist.
            // Retain the Liberty data, but no graph, net IDs or timing state.
            ck(count >= -3 && corners == n, "invalid readback request");
            g = Graph{};
            swap(g.lib, lib[0]);
            g.build("Polish" + to_string(-count - 1) + "/net.v", top);
            swap(g.lib, lib[0]);
            count = 0;
        }
        vector<tuple<int, int, int>> undo;
        for (int i = 0; i < count; i++) {
            int idx;
            string op, p;
            cin >> idx >> op >> p;
            auto &inst = g.cells.at(idx);
            auto &l = lib[0];
            auto &old = l.cells.at(inst.kind);
            if (op == "=") {
                int kind = l.ids.at(p);
                ck(l.cells[kind].at == old.at, "size pin layout");
                undo.emplace_back(idx, inst.kind, -1);
                inst.kind = kind;
            } else {
                auto &a = old.p[old.index(op)], &b = old.p[old.index(p)];
                ck(!a.out && !b.out, "input pins only");
                int u = inst.start + a.off, v = inst.start + b.off;
                undo.emplace_back(-1, u, v);
                swap(g.pins[u], g.pins[v]);
            }
        }
        for (int c = 0; c < corners; c++) {
            swap(g.lib, lib[c]);
            // Engine's three optional report streams stay unopened during screening.
            Engine e(g, dir + "/" + names.front() + ".libdata/disabled");
            e.prepare();
            for (int x = 2; x < g.n; x++)
                if (e.driver[x] >= 0)
                    e.propagate(x);
            e.checks();
            ck(!(e.cycles || e.missing || e.missingArcs) && e.su.checked > 0 &&
                   e.su.checked == e.ho.checked,
               "incomplete timing");
            double offset = cfg77.inmax + cfg77.outmax + cfg77.setup;
            cout << setprecision(12) << e.area << " " << e.period - offset - e.su.wns << " "
                 << e.ho.wns << " " << e.caps + e.slews + e.fanViolation << " " << e.tableMiss;
            // Rank arc opportunities by contribution to this path. Keep the
            // pin carrying the latest edge to prioritize relevant permutations.
            vector<tuple<float, int, string>> arc;
            for (int j = e.su.start * 2 + e.su.edge; j > 1;) {
                int i = e.driver[j / 2], u = e.s[j / 2].prior[j % 2];
                if (i < 0 || u < 2)
                    break;
                auto &inst = g.cells[i];
                for (auto &p : g.lib.cells[inst.kind].p)
                    if (!p.out && g.pins[inst.start + p.off] == u / 2) {
                        arc.emplace_back(e.s[j / 2].late[j % 2] - e.s[u / 2].late[u % 2], i,
                                         p.name);
                        break;
                    }
                j = u;
            }
            size_t m = min<size_t>(64, arc.size());
            partial_sort(arc.begin(), arc.begin() + m, arc.end(), greater<>());
            for (size_t j = 0; j < m; j++)
                cout << " " << get<1>(arc[j]) << ":" << get<2>(arc[j]);
            cout << '\n';
            swap(g.lib, lib[c]);
        }
        for (auto it = undo.rbegin(); it != undo.rend(); ++it) {
            auto [idx, a, b] = *it;
            if (idx < 0)
                swap(g.pins[a], g.pins[b]);
            else
                g.cells[idx].kind = a;
        }
        cout.flush();
    }
    return 0;
} catch (exception &e) {
    cerr << "polish80: " << e.what() << endl;
    return 1;
}
