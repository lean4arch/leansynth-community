// LeanSynth 0.71 NLDM audit: compiled from the linked structural Verilog, no synthesis calls.
#include <bits/stdc++.h>
using namespace std;
using V = vector<int>;
using S = string_view;
void ck(bool ok, const string &s) {
    if (!ok)
        throw runtime_error(s);
}
struct Table {
    int h, w;
    vector<float> x, y, z;
    void read(istream &f) {
        f >> h >> w;
        x.resize(h);
        y.resize(w);
        z.resize(h * w);
        for (auto *v : {&x, &y, &z})
            for (float &a : *v)
                f >> a;
    }
    static int slot(const vector<float> &v, float k) {
        int i = 0;
        while (i + 2 < int(v.size()) && v[i + 1] < k)
            ++i;
        return i;
    }
    inline float operator()(float a, float b) const {
        int i = slot(x, a), j = slot(y, b);
        float u = (a - x[i]) / (x[i + 1] - x[i]), v = (b - y[j]) / (y[j + 1] - y[j]);
        auto p = z.data() + i * w + j;
        float l = p[0] + v * (p[1] - p[0]), r = p[w] + v * (p[w + 1] - p[w]);
        return l + u * (r - l);
    }
};
struct Arc {
    int type, rel, pin, sense;
    Table t[4];
};
struct Pin {
    string name;
    int width, off;
    float cap[2], limit, trans;
    double maxFanout = 1e9;
    bool out;
};
struct Cell {
    string name;
    int kind, width = 0;
    double area;
    vector<Pin> p;
    map<string, int, less<>> at;
    vector<Arc> arcs;
    int index(S name) const {
        auto i = at.find(name);
        if (i == at.end())
            throw runtime_error("pin " + this->name + " " + string(name));
        return i->second;
    }
};
struct Library {
    vector<Cell> cells;
    map<string, int, less<>> ids;
    bool hasFanout = false;
    void read(string path) {
        ifstream f(path);
        string s;
        while (f >> s) {
            ck(s == "C", "invalid libdata");
            Cell c;
            int n;
            f >> c.name >> c.kind >> n >> c.area;
            ids[c.name] = cells.size();
            for (int i = 0; i < n; i++) {
                Pin p;
                string d;
                f >> p.name >> d >> p.width >> p.cap[0] >> p.cap[1] >> p.limit >> p.trans;
                p.off = c.width;
                p.out = d == "output";
                c.width += p.width;
                c.at[p.name] = i;
                c.p.push_back(p);
            }
            while (f >> s && s == "F") {
                string pin;
                f >> pin;
                auto &p = c.p.at(c.index(pin));
                f >> p.maxFanout;
                ck(p.out && isfinite(p.maxFanout) && p.maxFanout >= 0, "bad fanout");
                hasFanout = true;
            }
            while (s == "A") {
                Arc a;
                string pin, rel;
                f >> a.type >> pin >> rel >> a.sense;
                a.pin = c.index(pin);
                a.rel = c.index(rel);
                for (int j = 0; j < (a.type < 2 ? 4 : 2); j++) {
                    a.t[j].read(f);
                    ck(!a.t[j].h || (a.t[j].h >= 2 && a.t[j].w >= 2), "bad table " + c.name);
                }
                c.arcs.push_back(move(a));
                ck(bool(f >> s), "incomplete arc");
            }
            ck(s == "E" && c.width > 0 && !c.arcs.empty(), c.name + " arcs");
            cells.push_back(move(c));
        }
        ck(!cells.empty(), "empty library");
    }
};
struct DSU {
    V par{0, 1};
    int newnet() {
        int n = par.size();
        par.push_back(n);
        return n;
    }
    void grow(int n) {
        if (n >= int(par.size())) {
            int k = par.size();
            par.resize(n + 1);
            iota(par.begin() + k, par.end(), k);
        }
    }
    int root(int a) {
        while (par[a] != a) {
            par[a] = par[par[a]];
            a = par[a];
        }
        return a;
    }
    void join(int a, int b) {
        a = root(a);
        b = root(b);
        if (a == b)
            return;
        if (a < b)
            swap(a, b);
        if (a <= 1)
            throw runtime_error("shorted constants");
        par[a] = b;
    }
};
struct Instance {
    int kind, start, serial, parent;
};
struct Child {
    string type, name;
    vector<pair<string, V>> args;
};
struct Port {
    V bits;
    bool input;
};
struct Module {
    int id = 0;
    string name;
    DSU net;
    map<string, Port> ports;
    vector<Instance> inst;
    V pins;
    vector<Child> children;
    bool lean = false;
    int scalar(S x) {
        if (x.front() == '1')
            return x[3] - '0';
        int n = 0;
        if (lean) {
            if (x.substr(0, 11) != "__leaneda_w")
                throw runtime_error("Lean signal " + string(x));
            auto t = from_chars(x.data() + 11, x.data() + x.size(), n);
            if (t.ptr != x.data() + x.size())
                throw runtime_error("Lean name " + string(x));
            n += 2;
            net.grow(n);
            return n;
        }
        if (x.substr(0, 4) != "_ls[")
            throw runtime_error("signal " + string(x));
        from_chars(x.data() + 4, x.data() + x.size(), n);
        return n;
    }
    V bits(S t) {
        V v;
        const char *a = t.data(), *e = a + t.size();
        while (a < e) {
            if (*a == '{' || *a == '}' || *a == ',') {
                a++;
                continue;
            }
            if (*a == '1') {
                v.push_back(a[3] - 48);
                a += 4;
                continue;
            }
            if (*a != '_')
                throw runtime_error("bus " + string(t.substr(0, 60)));
            a += 4;
            int h = 0;
            a = from_chars(a, e, h).ptr;
            int l = h;
            if (a < e && *a == ':')
                a = from_chars(a + 1, e, l).ptr;
            if (a >= e || *a != ']' || l < 2 || l > h)
                throw runtime_error("bad vector");
            ++a;
            for (int k = h; k >= l; k--)
                v.push_back(k);
        }
        reverse(v.begin(), v.end());
        return v;
    }
    void addPort(S d) {
        bool in = d.substr(0, 5) == "input";
        d.remove_prefix(in ? 6 : 7);
        int w = 1;
        if (d.front() == '[') {
            w = atoi(d.data() + 1) + 1;
            d.remove_prefix(d.find(']') + 2);
        }
        if (!ports.emplace(string(d), Port{V(w, -1), in}).second)
            throw runtime_error("duplicate " + string(d));
    }
    void read(string header, istream &f, Library &lib) {
        size_t k = header.find('(');
        name = header.substr(7, k - 7);
        S h(header.data() + k + 1, header.size() - k - 3);
        lean = h.substr(0, 6) != "input " && h.substr(0, 7) != "output ";
        if (!lean)
            while (!h.empty()) {
                size_t comma = h.find(',');
                addPort(h.substr(0, comma));
                if (comma == S::npos)
                    break;
                h.remove_prefix(comma + 1);
            }
        string l;
        while (getline(f, l)) {
            if (l == "endmodule")
                break;
            if (l.empty())
                continue;
            if (lean) {
                S d = l;
                d.remove_prefix(d.find_first_not_of(' '));
                if (d.substr(0, 6) == "input " || d.substr(0, 7) == "output ") {
                    addPort(d.substr(0, d.size() - 1));
                    continue;
                }
                if (d.substr(0, 5) == "wire ")
                    continue;
                l.erase(remove(l.begin(), l.end(), ' '), l.end());
                if (l.substr(0, 6) == "assign")
                    l.insert(6, " ");
                else {
                    auto i = l.find("__leaneda_");
                    ck(i != string::npos, l);
                    l.insert(i, " ");
                }
            }
            S v = l;
            if (v.substr(0, 6) == "wire [") {
                net.grow(atoi(l.c_str() + 6));
                continue;
            }
            if (v.substr(0, 7) == "assign ") {
                size_t k = v.find('=');
                S lhs = v.substr(7, k - 7), rhs = v.substr(k + 1, v.size() - k - 2);
                if (lean) {
                    auto wire = [](S s) { return s[0] == '_' || s[0] == '1'; };
                    if (wire(lhs) && wire(rhs)) {
                        int a = scalar(lhs), b = scalar(rhs);
                        net.join(a, b);
                    } else {
                        auto p = wire(lhs) ? rhs : lhs;
                        int i = 0;
                        if (p.find('[') != S::npos) {
                            i = atoi(p.data() + p.find('[') + 1);
                            p = p.substr(0, p.find('['));
                        }
                        ports.at(string(p)).bits.at(i) = scalar(wire(lhs) ? lhs : rhs);
                    }
                } else {
                    auto wire = [](S s) {
                        return s[0] == '{' || s[0] == '1' || s.substr(0, 4) == "_ls[";
                    };
                    if (!wire(lhs))
                        ports.at(string(lhs)).bits = bits(rhs);
                    else if (!wire(rhs))
                        ports.at(string(rhs)).bits = bits(lhs);
                    else {
                        V a = bits(lhs), b = bits(rhs);
                        ck(a.size() == b.size(), "alias");
                        for (size_t i = 0; i < a.size(); i++)
                            net.join(a[i], b[i]);
                    }
                }
                continue;
            }
            size_t sp = v.find(' '), beg = v.find('(');
            S type = v.substr(0, sp), ins = v.substr(sp + 1, beg - sp - 1);
            auto it = lib.ids.find(type);
            Cell *c = nullptr;
            int off = pins.size();
            if (it == lib.ids.end()) {
                if (lean)
                    throw runtime_error("missing library cell " + string(type));
                children.push_back({string(type), string(ins), {}});
            } else {
                c = &lib.cells[it->second];
                int id = 0;
                size_t t = ins.find_first_of("0123456789");
                if (t != S::npos)
                    from_chars(ins.data() + t, ins.data() + ins.size(), id);
                inst.push_back({it->second, off, id, 0});
                pins.resize(off + c->width, -1);
            }
            for (size_t i = beg + 1; i < v.size() && v[i] == '.';) {
                size_t p = v.find('(', i), q = v.find(')', p);
                S pin = v.substr(i + 1, p - i - 1), wire = v.substr(p + 1, q - p - 1);
                i = q + 2;
                if (!c)
                    children.back().args.emplace_back(string(pin), bits(wire));
                else {
                    auto &a = c->p[c->index(pin)];
                    int *dst = pins.data() + off + a.off;
                    if (wire.empty()) {
                        if (!a.out)
                            throw runtime_error("open sink");
                        fill_n(dst, a.width, 0);
                    } else if (a.width == 1)
                        *dst = scalar(wire);
                    else {
                        V xs = bits(wire);
                        ck(xs.size() == size_t(a.width), "macro width");
                        copy(xs.begin(), xs.end(), dst);
                    }
                }
            }
        }
        ck(l == "endmodule", "incomplete " + name);
        for (auto &[n, p] : ports)
            for (int &b : p.bits) {
                ck(b >= 0, n);
                b = net.root(b);
            }
        for (int &x : pins) {
            if (x < 0 || x >= int(net.par.size()))
                throw runtime_error("unconnected pin " + name);
            x = net.root(x);
        }
        for (auto &c : children)
            for (auto &[k, v] : c.args)
                for (auto &x : v)
                    x = net.root(x);
    }
};
struct Path {
    int parent;
    string name, type;
};
struct Graph {
    Library lib;
    map<string, Module> modules;
    vector<Path> paths;
    vector<Instance> cells;
    V pins;
    vector<pair<int, string>> inputs, outputs;
    DSU nets;
    int n;
    int expand(Module &m, int parent, string ins, V &map1) {
        int id = paths.size();
        paths.push_back({parent, ins, m.name});
        auto wire = [&](int x) -> int {
            if (x < 2)
                return x;
            if (!map1[x])
                map1[x] = nets.newnet();
            return map1[x];
        };
        if (parent < 0)
            for (auto &[key, p] : m.ports)
                for (int j = 0; j < int(p.bits.size()); j++) {
                    string name =
                        key + (p.bits.size() == 1 ? string("") : "[" + to_string(j) + "]");
                    (p.input ? inputs : outputs).emplace_back(wire(p.bits[j]), name);
                }
        int offset = pins.size();
        for (auto x : m.pins)
            pins.push_back(wire(x));
        for (auto a : m.inst) {
            a.start += offset;
            a.parent = id;
            cells.push_back(a);
        }
        for (auto &sub : m.children) {
            auto &z = modules.at(sub.type);
            V tr(z.net.par.size());
            for (auto &[p, v] : sub.args) {
                auto &port = z.ports.at(p);
                if (v.empty()) {
                    ck(!port.input, "floating");
                    continue;
                }
                ck(v.size() == port.bits.size(), p + " mismatch");
                for (size_t j = 0; j < v.size(); j++) {
                    int u = port.bits[j], b = wire(v[j]);
                    if (u < 2)
                        nets.join(u, b);
                    else if (tr[u])
                        nets.join(tr[u] - 1, b);
                    else
                        tr[u] = b + 1;
                }
            }
            for (int &x : tr)
                if (x) {
                    x--;
                    if (x <= 1) {
                        int alias = nets.newnet();
                        nets.join(x, alias);
                        x = alias;
                    }
                }
            expand(z, id, sub.name, tr);
        }
        return id;
    }
    void build(string fn, string top) {
        ifstream f(fn);
        string h;
        while (getline(f, h)) {
            if (h.empty() || h.substr(0, 2) == "//")
                continue;
            ck(h.substr(0, 7) == "module ", h.substr(0, 80));
            Module m;
            try {
                m.read(h, f, lib);
            } catch (exception &e) {
                cerr << "reading " << m.name << " " << h.substr(0, 100) << endl;
                throw;
            }
            string k = m.name;
            ck(modules.emplace(k, move(m)).second, k);
        }
        cerr << "read " << modules.size() << " modules\n";
        auto &x = modules.at(top);
        V tr(x.net.par.size());
        if (std::filesystem::file_size(fn) > (1ULL << 30)) {
            cells.reserve(55000000);
            pins.reserve(190000000);
            nets.par.reserve(65000000);
        }
        expand(x, -1, top, tr);
        for (int &i : pins)
            i = nets.root(i);
        for (auto *a : {&inputs, &outputs})
            for (auto &[i, s] : *a)
                i = nets.root(i);
        n = nets.par.size();
        V().swap(nets.par);
        modules.clear();
        cerr << n << " net IDs, " << paths.size() << " blocks, " << cells.size() << " cells, "
             << pins.size() << " pins\n";
    }
    string path(int i) const {
        return paths[i].parent < 0 ? paths[i].name : path(paths[i].parent) + "/" + paths[i].name;
    }
    string name(int i) const {
        if (i < 0)
            return "PI";
        auto &a = cells[i];
        return path(a.parent) + "/u" + to_string(a.serial) + "(" + paths[a.parent].type + "." +
               lib.cells[a.kind].name + ")";
    }
    template <class T> void bulk(fstream &f, vector<T> &v, bool load) {
        uint64_t size = v.size();
        if (load) {
            f.read((char *)&size, 8);
            v.resize(size);
            f.read((char *)v.data(), size * sizeof(T));
        } else {
            f.write((char *)&size, 8);
            f.write((char *)v.data(), size * sizeof(T));
        }
    }
    void binary(string p, bool load) {
        fstream f(p, ios::binary | (load ? ios::in : ios::out));
        f.exceptions(ios::failbit | ios::badbit);
        if (!load) {
            f << n << " " << paths.size() << " " << inputs.size() << " " << outputs.size() << "\n";
            for (auto &x : paths)
                f << x.parent << " " << x.name << " " << x.type << "\n";
            for (auto *a : {&inputs, &outputs})
                for (auto &[i, s] : *a)
                    f << i << " " << s << "\n";
            for (auto &c : lib.cells) {
                f << c.name << " " << c.width;
                for (auto &p : c.p)
                    f << " " << p.name;
                f << "\n";
            }
        } else {
            int a, b, c;
            f >> n >> a >> b >> c;
            paths.resize(a);
            inputs.resize(b);
            outputs.resize(c);
            for (auto &x : paths)
                f >> x.parent >> x.name >> x.type;
            for (auto *a : {&inputs, &outputs})
                for (auto &[i, s] : *a)
                    f >> i >> s;
            for (auto &cell : lib.cells) {
                string s;
                int w;
                f >> s >> w;
                ck(s == cell.name && w == cell.width, "library shape");
                for (auto &p : cell.p) {
                    f >> s;
                    ck(s == p.name, "pin shape");
                }
            }
            f.get();
        }
        bulk(f, cells, load);
        bulk(f, pins, load);
    }
};
#include "prop71.inc"

// One worker per immutable library and SDC. A new graph and a new Engine per
// corner avoid sharing any timing or netlist state between candidates.
static int batch(int argc, char **argv) {
    ck(argc >= 4, "usage: sta71 batch LIB_DIR CORNER ...");
    vector<string> views(argv + 3, argv + argc);
    vector<Library> libs(views.size());
    for (size_t i = 0; i < views.size(); ++i) {
        auto &lib = libs[i];
        lib.read(string(argv[2]) + "/" + views[i] + ".libdata");
        ck(lib.ids == libs.front().ids, "library shape");
        for (auto &[key, id] : lib.ids) {
            auto &a = lib.cells[id], &b = libs.front().cells[id];
            ck(a.at == b.at && a.width == b.width && a.kind == b.kind, "cell shape");
            for (size_t k = 0; k < a.p.size(); ++k)
                ck(a.p[k].out == b.p[k].out && a.p[k].width == b.p[k].width, "pin shape");
        }
    }
    string file, top, dir;
    while (getline(cin, file)) {
        ck(bool(getline(cin, top) && getline(cin, dir)), "incomplete batch request");
        ofstream log(dir + "/timing.log", ios::app);
        ck(log.good(), "timing log");
        auto *prev = cerr.rdbuf(log.rdbuf());
        try {
            Graph g;
            swap(g.lib, libs.front());
            g.build(file, top);
            g.binary(dir + "/dag", false);
            swap(g.lib, libs.front());
            for (size_t i = 0; i < views.size(); ++i) {
                swap(g.lib, libs[i]);
                analyze(g, views[i], dir + "/" + views[i]);
                swap(g.lib, libs[i]);
            }
        } catch (...) {
            cerr.rdbuf(prev);
            throw;
        }
        cerr.rdbuf(prev);
        cout << "done" << endl;
    }
    return 0;
}
int main(int argc, char **argv) try {
    if (argc >= 2 && string(argv[1]) == "batch")
        return batch(argc, argv);
    if (argc != 6)
        throw runtime_error(
            "usage: sta71 build|check LIBDATA netlist|graph top|corner graph|report_prefix");
    Graph g;
    g.lib.read(argv[2]);
    if (string(argv[1]) == "build") {
        g.build(argv[3], argv[4]);
        g.binary(argv[5], false);
    } else {
        g.binary(argv[3], true);
        analyze(g, argv[4], argv[5]);
    }
    return 0;
} catch (exception &e) {
    cerr << "error " << e.what() << endl;
    return 1;
}
