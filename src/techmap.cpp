// Technology-neutral dual-phase cut mapping and combinational NLDM analysis.
// Node numbers in the input graph are positive ANDs, low bit is the polarity.
#include <algorithm>
#include <array>
#if defined(_GLIBCXX_RELEASE) && _GLIBCXX_RELEASE >= 11 && !defined(LEANSYNTH_STREAM_NLDM)
#include <charconv>
#endif
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <tuple>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

namespace {
void need(bool condition, const string &msg) {
    if (!condition) throw runtime_error(msg);
}
constexpr double inf = 1e50;
constexpr int W=6;
using Pins = array<int, W>;
using Word = uint64_t;
constexpr Word columns[W]={0xaaaaaaaaaaaaaaaaULL,0xccccccccccccccccULL,
    0xf0f0f0f0f0f0f0f0ULL,0xff00ff00ff00ff00ULL,
    0xffff0000ffff0000ULL,0xffffffff00000000ULL};
Word mask(int n) { return ~Word(0) >> (64-(1<<n)); }
Word complementInputs(Word t,int phase) {
    for(int p=0;phase;++p,phase>>=1) if(phase&1) {
        int delta=1<<p;
        t=((t&columns[p])>>delta)|((t&~columns[p])<<delta);
    }
    return t;
}
// Parse complete NLDM fields directly in the file buffer. Never consume a
// partial token: the formatted reader handles refill, signs and range edges.
struct Database : filebuf {
    istream in{this};
    explicit Database(const char *path) {
        need(open(path,ios::in)!=nullptr,"invalid cell database");
    }
    bool number(double &v) {
#if defined(_GLIBCXX_RELEASE) && _GLIBCXX_RELEASE >= 11 && !defined(LEANSYNTH_STREAM_NLDM)
        while(gptr()!=egptr() && *gptr()==' ') gbump(1);
        if(gptr()!=egptr()) {
            const auto r=std::from_chars(gptr(),egptr(),v);
            if(r.ec==errc{} && r.ptr!=egptr() &&
               (*r.ptr==' ' || *r.ptr=='\n' || *r.ptr=='\r' || *r.ptr=='\t')) {
                gbump(int(r.ptr-gptr()));
                return true;
            }
        }
#endif
        return bool(in>>v);
    }
};
struct Table {
    vector<double> x, y, z;
    bool operator<(const Table &b) const {
        return tie(x,y,z)<tie(b.x,b.y,b.z);
    }
    void read(Database &db) {
        auto &in=db.in;
        int nx, ny;
        in >> nx >> ny;
        need(in && nx > 0 && ny > 0 && nx <= 2048 && ny <= 2048, "bad NLDM dimensions");
        x.resize(nx); y.resize(ny); z.resize(nx * ny);
        for (auto *v : {&x, &y, &z}) {
            for (double &value : *v) {
                need(db.number(value) && isfinite(value), "bad NLDM table");
            }
            if (v != &z)
                for (size_t i = 1; i < v->size(); ++i)
                    need(v->at(i) > v->at(i - 1), "NLDM axis is not increasing");
        }
    }
    static int bracket(const vector<double> &axis, double v, double &w) {
        if (axis.size() == 1) { w = 0; return 0; }
        int i = 1;
        while (size_t(i + 1) < axis.size() && axis[i] < v) ++i;
        w = (v - axis[i-1]) / (axis[i] - axis[i-1]);
        return i-1;
    }
    double at(double slew, double load, int &extrapolated) const {
        extrapolated += (x.size()>1 && (slew < x.front() || slew > x.back())) ||
                        (y.size()>1 && (load < y.front() || load > y.back()));
        double dx, dy;
        int i = bracket(x, slew, dx), j = bracket(y, load, dy);
        int k = i * int(y.size()) + j;
        int l = k + int(x.size() > 1) * int(y.size());
        int s = int(y.size() > 1);
        double a = z[k] + (z[k+s]-z[k]) * dy;
        double b = z[l] + (z[l+s]-z[l]) * dy;
        return max(0., a + (b-a) * dx);
    }
};
struct Arc {
    int pin, sense;
    Table delay[2], slew[2];
    auto key() const {return tie(pin,sense,delay[0],delay[1],slew[0],slew[1]);}
    bool operator<(const Arc &b) const {return key()<b.key();}
};
struct View {
    double cap[W]{}, maxCap, maxSlew, maxFan;
    vector<Arc> arcs;
    bool operator<(const View &b) const {
        for(int j=0;j<W;++j) if(cap[j]!=b.cap[j]) return cap[j]<b.cap[j];
        return tie(maxCap,maxSlew,maxFan,arcs)<tie(b.maxCap,b.maxSlew,b.maxFan,b.arcs);
    }
};
struct Cell {
    string name, pin[W], output;
    int n, group=0, physical;
    Word truth;
    double area, maxCap=inf, pinCap=0, delay=0;
    vector<View> view;
    // Only Boolean and characterized data. Preserve the actual pin order.
    auto key() const {return tie(n,truth,area,delay,pinCap,maxCap,view);}
};
struct Gate {
    int c = -1;
    Pins args{};
    int owner = 0;
    bool aux = false; // Internal to a proved cut, without an AIG literal identity.
};
struct Match {
    int c, phase;
    Pins perm;
};
struct Library {
    vector<string> corners;
    vector<Cell> cells;
    vector<vector<int>> sizes;
    map<pair<string,string>,int> ids;
    vector<vector<int>> outputs;
    unordered_map<Word,vector<Match>> functions[W+1];
    struct Joint {Match match; vector<Word> truth;};
    unordered_map<Word,vector<Joint>> joint[W+1];
    int width=2;
    double capUnit=inf, areaUnit=inf, timeUnit=inf;
    int inv = -1;
    Library(const char *path) {
        Database db(path);
        auto &in=db.in;
        int nv, nc;
        in >> nv >> nc;
        need(in && nv > 0 && nv <= 4096 && nc > 0 && nc <= 1000000, "invalid cell database");
        corners.resize(nv);
        for (auto &s : corners) {
            in >> s;
            need(s.find_first_of("\"\\") == string::npos, "bad corner name");
        }
        cells.resize(nc);
        map<string,int> names;
        for (int i=0; i<nc; ++i) {
            Cell &c=cells[i];
            in >> c.name >> c.area >> c.n;
            need(in && c.area > 0 && c.n >= 1 && c.n <= W, "invalid area or cell support");
            width=max(width,c.n);
            for(int j=0; j<c.n; ++j) in >> c.pin[j];
            in >> c.output >> c.truth;
            need(in && !(c.truth & ~mask(c.n)), "bad truth table");
            need(ids.emplace(make_pair(c.name,c.output),i).second, "repeated output");
            c.physical=names.emplace(c.name,int(names.size())).first->second;
            if(c.physical==int(outputs.size())) outputs.emplace_back();
            auto &ports=outputs[c.physical];
            if(!ports.empty()) {
                auto &first=cells[ports.front()];
                need(first.n==c.n && first.area==c.area && equal(c.pin,c.pin+c.n,first.pin),
                     "inconsistent cell views");
            }
            ports.push_back(i);
            c.view.resize(nv);
            for(auto &v:c.view) {
                for(int j=0; j<c.n; ++j) {
                    in >> v.cap[j];
                    if(v.cap[j]>0) capUnit=min(capUnit, v.cap[j]);
                    c.pinCap=max(c.pinCap,v.cap[j]);
                }
                int na;
                in >> v.maxCap >> v.maxSlew >> v.maxFan >> na;
                need(in && na>0 && na<=1000000, "missing or invalid combinational arcs");
                c.maxCap=min(c.maxCap,v.maxCap);
                v.arcs.resize(na);
                for(auto &a:v.arcs) {
                    in >> a.pin >> a.sense;
                    need(in && a.pin>=0 && a.pin<c.n && abs(a.sense)<=1, "invalid arc pin/sense");
                    for(auto &t:a.delay) t.read(db);
                    for(auto &t:a.slew) t.read(db);
                }
            }
            areaUnit=min(areaUnit,c.area);
        }
        if(capUnit==inf) capUnit=0.001;
        for(auto &c:cells) {
            for(auto &v:c.view) for(auto &a:v.arcs) for(auto &t:a.delay) {
                int dummy=0;
                c.delay=max(c.delay,t.at(t.x[t.x.size()/2],capUnit*3,dummy));
            }
            if(c.delay>0) timeUnit=min(timeUnit,c.delay);
        }
        if(timeUnit==inf) timeUnit=1;
        // Resolve all equal-cost choices before any mapper keeps a row ID.
        // Sort complete physical cells. Each output retains its own pin names,
        // function and arc tables. Renumber every reference together.
        auto less=[&](int a,int b){return cells[a].key()<cells[b].key();};
        for(auto &ports:outputs) stable_sort(ports.rbegin(),ports.rend(),less);
        stable_sort(outputs.begin(),outputs.end(),[&](const auto &a,const auto &b) {
            return lexicographical_compare(a.begin(),a.end(),b.begin(),b.end(),less);
        });
        map<pair<int,Word>,int> groups;
        vector<Cell> ordered;
        ordered.reserve(cells.size());
        for(int p=0;p<int(outputs.size());++p) for(int &id:outputs[p]) {
            Cell &c=ordered.emplace_back(move(cells[id]));
            id=int(ordered.size())-1;
            ids.at({c.name,c.output})=id;
            c.physical=p;
            c.group=groups.emplace(make_pair(c.n,c.truth),int(groups.size())).first->second;
            if(c.group==int(sizes.size())) sizes.emplace_back();
            sizes[c.group].push_back(id);
        }
        cells.swap(ordered);
        for(auto &g:sizes)
            stable_sort(g.begin(),g.end(),[&](int a,int b){return cells[a].area < cells[b].area;});
    }

    // Enumerate pin permutations and complemented input assignments once per
    // function, retaining the smallest representative for each phase pattern.
    void catalogue(bool requireInv=true) {
        for(auto &group:sizes) {
            int i=group.front();
            auto &c=cells[i];
            if ((c.truth&1) && !(c.truth >> ((1<<c.n)-1)) &&
                (inv<0 || c.area<cells[inv].area)) inv=i;
        }
        map<pair<int,vector<Word>>,int> representatives;
        for(auto &ports:outputs) if(ports.size()>1) {
            vector<Word> signature;
            for(int id:ports) signature.push_back(cells[id].truth);
            int i=ports.front();
            auto p=representatives.emplace(make_pair(cells[i].n,signature),i).first;
            if(cells[i].area<cells[p->second].area) p->second=i;
        }
        set<int> active;
        for(auto &entry:representatives) active.insert(entry.second);
        for(auto &ports:outputs) {
            int i=ports.front();
            auto &c=cells[i];
            if(ports.size()==1 && sizes[c.group].front()!=i) continue;
            if(ports.size()>1 && !active.count(i)) continue;
            Pins perm{};
            iota(perm.begin(),perm.begin()+c.n,0);
            set<vector<Word>> seen;
            do {
                vector<Word> base(ports.size());
                for(int a=0;a<(1<<c.n);++a) {
                    int b=0;
                    for(int k=0;k<c.n;++k) b |= ((a>>perm[k])&1)<<k;
                    for(size_t j=0;j<ports.size();++j)
                        base[j] |= ((cells[ports[j]].truth>>b)&1)<<a;
                }
                if(!seen.insert(base).second) continue;
                vector<Word> target(base.size());
                for(int phase=0;phase<(1<<c.n);++phase) {
                    for(size_t j=0;j<ports.size();++j) {
                        int id=ports[j];
                        target[j]=complementInputs(base[j],phase);
                        auto &v=functions[c.n][target[j]];
                        auto p=find_if(v.begin(),v.end(),[&](const Match &m){return m.phase==phase;});
                        if(p==v.end()) v.push_back({id,phase,perm});
                        else if(c.area<cells[p->c].area) *p={id,phase,perm};
                    }
                    if(ports.size()>1)
                        for(Word t:target) joint[c.n][t].push_back({{i,phase,perm},target});
                }
            } while(next_permutation(perm.begin(),perm.begin()+c.n));
        }
        need(!requireInv || inv>=0, "No inverter or inverting cell with tied pins");
    }
};
struct Design {
    int ni,no,ng,n;
    vector<string> header, inputs, outputs;
    vector<int> ports, fan, roots;
    // Reserved output-delay branches are outside the Boolean mapper's slot
    // range. Neither the AIG nor the PI loads inside logic cones are edited.
    vector<int> padHint;
    vector<array<int,2>> edge;
    vector<Gate> net;
    vector<string> inst,markers;
    vector<int> order;
    string prefix="ls_";
    Design(const char *path, const Library &l, bool sta) {
        ifstream f(path);
        int nh;
        f >> ni >> no >> ng >> nh;
        need(f && ni>0 && no>0 && ng>=0 && nh>0 && ni<=1000000 && no<=1000000 && ng<=100000000, "bad network size");
        n=ni+ng+1;
        string line;
        getline(f,line);
        for(int i=0;i<nh;++i) {
            getline(f,line);
            header.push_back(line);
            while(line.find(prefix)!=string::npos) prefix+="x";
        }
        inputs.resize(ni); outputs.resize(no); ports.resize(no);
        for(auto &s:inputs) f >> s;
        fan.resize(n);
        for(int j=0;j<no;++j) {
            f >> outputs[j] >> ports[j];
            need(f && ports[j]>=0 && ports[j]<2*n &&
                 (!sta || ports[j]<2 || !(ports[j]&1)), "invalid output");
            ++fan[ports[j]/2];
        }
        edge.resize(n); net.resize(n*2);
        if(sta) inst.resize(n*2);
        int first=0;
        set<int> visited;
        auto finish=[&]() {
            if(first) need(visited.size()==l.outputs[l.cells[net[first].c].physical].size(),
                           "incomplete mapped cell output set");
        };
        for(int i=ni+1;i<n;++i) {
            if(!sta) {
                for(int &a:edge[i]) {
                    f >> a;
                    need(f && a>=2 && a<2*i,"bad AIG edge");
                    ++fan[a/2];
                }
            } else {
                string cell,y;
                int k;
                f >> cell >> inst[i*2] >> y >> k;
                auto id=l.ids.find({cell,y});
                need(f && id!=l.ids.end(), "unknown mapped output "+cell+"."+y);
                Gate &g=net[i*2]; g.c=id->second;
                auto &c=l.cells.at(g.c);
                need(c.n==k && y==c.output,"inconsistent output pin or pin count");
                for(int p=0;p<k;++p) {
                    string pin;
                    f >> pin >> g.args[p];
                    need(f && pin==c.pin[p] && g.args[p]>=0 && g.args[p]<2*i &&
                         (g.args[p]<2 || !(g.args[p]&1)),"inconsistent mapped cell input");
                }
                if(first && inst[first]==inst[2*i]) {
                    need(l.cells[net[first].c].physical==c.physical && net[first].args==g.args,
                         "inconsistent mapped instance");
                    g.owner=first;
                } else {
                    finish(); visited.clear(); first=2*i;
                }
                need(visited.insert(g.c).second,"repeated mapped output");
                order.push_back(2*i);
            }
        }
        finish();
        roots=ports;
        // Preserve proof hints only for a complete, distinct set of n<id>
        // wires in the collision-free namespace of this module. The names
        // are never fed to the cut checker, mapper or timing algorithms.
        string tag;
        if(sta && (f>>tag) && tag=="markers") {
            const string stem=prefix+"n";
            set<string> seen;
            vector<string> hints(n);
            for(int i=ni+1;i<n;++i) {
                auto &name=hints[i];
                if(!(f>>name) || name.compare(0,stem.size(),stem)!=0 ||
                   name.size()<=stem.size() || name.size()>stem.size()+10 ||
                   name.find_first_not_of("0123456789",stem.size())!=string::npos ||
                   !seen.insert(name).second) break;
            }
            if(int(seen.size())==ng) markers.swap(hints);
        }
    }
    string name(int a) const {
        if(a<2) return a ? "1'b1" : "1'b0";
        if(!(a&1) && a<=ni*2) return inputs[a/2-1];
        if(a>=2*n) return prefix+"pad_"+to_string(padHint.at(a-2*n))+"_"+to_string(a);
        if(!markers.empty() && !net[a].aux && !(a&1)) return markers[a/2];
        return prefix+(net[a].aux?"aux_":"n")+to_string(a);
    }
    int owner(int a) const {return net[a].owner?net[a].owner:a;}
    string instance(int a) const {return inst.empty()?prefix+"g"+to_string(owner(a)):inst[a];}
    void write(const string &path,const Library &l) const {
        ofstream f(path);
        for(auto &s:header) f << s << '\n';
        map<int,map<int,int>> groups;
        for(int i:order) {
            f<<"  wire "<<name(i)<<";\n";
            auto &c=l.cells[net[i].c];
            if(l.outputs[c.physical].size()>1)
                groups[owner(i)][net[i].c]=i;
        }
        auto unused=[&](int a,int c){return prefix+"unused_"+to_string(a)+"_"+to_string(c);};
        for(auto &[a,pins]:groups) {
            auto &ports=l.outputs[l.cells[net[a].c].physical];
            for(int p:ports) if(!pins.count(p)) f<<"  wire "<<unused(a,p)<<";\n";
        }
        for(int i:order) {
            auto &g=net[i];
            auto &c=l.cells[g.c];
            auto &ports=l.outputs[c.physical];
            int a=owner(i);
            if(ports.size()>1 && !groups.count(a)) continue;
            f<<"  "<<c.name<<' '<<instance(i)<<" (";
            for(int p=0;p<c.n;++p) f<<'.'<<c.pin[p]<<'('<<name(g.args[p])<<"), ";
            if(ports.size()==1) f<<'.'<<c.output<<'('<<name(i)<<')';
            else {
                auto &pins=groups.at(a);
                for(int p:ports) {
                    if(p!=ports.front()) f<<", ";
                    f<<'.'<<l.cells[p].output<<'('<<(pins.count(p)?name(pins.at(p)):unused(a,p))<<')';
                }
                groups.erase(a);
            }
            f<<");\n";
        }
        for(int i=0;i<no;++i) f<<"  assign "<<outputs[i]<<" = "<<name(ports[i])<<";\n";
        f<<"endmodule\n";
        f.close();
        need(f.good(),"netlist write failed");
    }
};

struct Sdc {
    double period,setup,hold,clk,slew,load,inmin,inmax,outmin,outmax,maxSlew,maxCap,maxFan;
    vector<double> inLo,inHi,inSlew,outLo,outHi,outLoad;
    Sdc(const char *path, const Design &d) {
        ifstream f(path);
        f>>period>>setup>>hold>>clk>>slew>>load>>inmin>>inmax>>outmin>>outmax>>maxSlew>>maxCap>>maxFan;
        need(f && period>0, "invalid timing.params");
        inLo.assign(d.ni,inmin);inHi.assign(d.ni,inmax);inSlew.assign(d.ni,slew);
        outLo.assign(d.no,outmin);outHi.assign(d.no,outmax);outLoad.assign(d.no,load);
        string name,key;
        double value;
        while(f>>name) {
            f>>key>>value;
            need(f.good() && isfinite(value),"invalid port constraint");
            bool seen=false;
            auto apply=[&](const vector<string>& names, vector<double>& data) {
                for(size_t i=0;i<names.size();++i)
                    if(names[i]==name || names[i].find(name+"[")==0) {data[i]=value;seen=true;}
            };
            if(key=="in_min") apply(d.inputs,inLo);
            if(key=="in_max") apply(d.inputs,inHi);
            if(key=="input_slew") apply(d.inputs,inSlew);
            if(key=="out_min") apply(d.outputs,outLo);
            if(key=="out_max") apply(d.outputs,outHi);
            if(key=="load") apply(d.outputs,outLoad);
            need(seen,"unsupported SDC override "+name+" "+key);
        }
    }
    double budget() const {return period-setup-inmax-outmax;}
};

struct Cut {
    Word truth;
    Pins leaf;
    int n;
};
constexpr int K = 8;
struct Cuts {
    int size=0;
    Cut a[K];
    int slot(const Cut &u) const {
        int count=0,worst=1;
        for(int i=0;i<size;++i) {
            if(a[i].leaf==u.leaf) return -1;
            if(a[i].n<u.n && includes(u.leaf.begin(),u.leaf.begin()+u.n,
                                     a[i].leaf.begin(),a[i].leaf.begin()+a[i].n))
                return -1;
            if(a[i].n==u.n) ++count;
        }
        for(int i=1;i<size;++i)
            if(a[i].n>u.n && includes(a[i].leaf.begin(),a[i].leaf.begin()+a[i].n,
                                      u.leaf.begin(),u.leaf.begin()+u.n)) return i;
        if(size<K) return size;
        // Keep short cuts and reserve paths for reaching wider support.
        for(int i=2;i<size;++i) if(a[i].n>=a[worst].n) worst=i;
        if(!count) {
            for(int i=size-1;i>1;--i)
                for(int j=1;j<i;++j) if(a[i].n==a[j].n) return i;
        }
        if(u.n<a[worst].n)
            for(int i=size-1;i>1;--i) if(a[i].n>u.n)
                for(int j=1;j<i;++j) if(a[i].n==a[j].n) return i;
        // A deep reconvergent cut can be discovered late in the merge order.
        // Retain at least one such boundary at each support size.
        if(count>1 && u.n>2) {
            int candidate=-1;
            for(int i=2;i<size;++i) if(a[i].n==u.n &&
                    u.leaf<a[i].leaf && (candidate<0 || a[candidate].leaf<a[i].leaf))
                candidate=i;
            return candidate;
        }
        return -1;
    }
};

struct Score {
    double delay=inf,flow=inf,cost=inf;
    Gate gate;
};
struct Policy {
    double delayWeight, sizeFactor, reuse;
    int cuts;
};
struct Mapper {
    Design &d;
    const Library &l;
    const Sdc &s;
    vector<Cuts> cuts;
    vector<Score> dp;
    vector<double> refs, load;
    vector<int> live;
    // A refinement starts from physical signals, unrelated to the literal
    // numbering of any earlier AIG. Freeze the validated import for proof.
    const bool imported;
    vector<Gate> referenceGates;
    struct Bundle {
        Pins args;
        vector<pair<int,int>> drives;  // literal, physical output view
        int owner=0;
    };
    vector<Bundle> bundles;
    mutable vector<pair<uint64_t,Word>> memo;
    mutable bool overflow=false;
    mutable uint64_t traversal=0;
    Mapper(Design &d,const Library &l,const Sdc &s,bool mapped=false):
                    d(d),l(l),s(s),cuts(mapped?0:d.n),dp(mapped?0:d.n*2),
                    refs(mapped?0:d.n*2,1),load(d.n*2),live(d.n*2),imported(mapped),memo(d.n) {
        if(imported) {
            referenceGates=d.net;
            return;
        }
        for(int i=1;i<d.n;++i) {
            auto &out=cuts[i];
            out.a[out.size++]={2,{i},1};
            refs[2*i]=refs[2*i+1]=max(1,d.fan[i]);
            if(i>d.ni) {
                auto e=d.edge[i];
                const auto &a=cuts[e[0]/2],&b=cuts[e[1]/2];
                for(int k=0;k<a.size;++k)
                    for(int j=0;j<b.size;++j) {
                        auto &x=a.a[k], &y=b.a[j];
                        int z[2*W];
                        int n=int(set_union(x.leaf.begin(),x.leaf.begin()+x.n,
                            y.leaf.begin(),y.leaf.begin()+y.n,z)-z);
                        if(n>l.width) continue;
                        Cut w{0,{},n};
                        copy(z,z+n,w.leaf.begin());
                        int slot=out.slot(w);
                        if(slot<0) continue;
                        // A leaf of one sibling may be internal to the other.
                        // Stop at the merged boundary on *both* branches.
                        ++traversal; overflow=false;
                        w.truth=table(2*i,w.leaf,n);
                        if(!overflow) {
                            out.a[slot]=w;
                            if(slot==out.size) ++out.size;
                        }
                    }
            }
        }
        findBundles();
    }
    // Look up entire tuples of Boolean functions under one permutation and
    // phase assignment. The circuit and Liberty names do not affect matches.
    void findBundles() {
        struct Hash {
            size_t operator()(const Pins &a) const {
                size_t h=0;
                for(int i:a) h=31*h+i;
                return h;
            }
        };
        using Root=pair<Word,int>;
        unordered_map<Pins,vector<Root>,Hash> roots;
        for(int i=d.ni+1;i<d.n;++i) {
            for(int k=1;k<cuts[i].size;++k) {
                auto &u=cuts[i].a[k];
                auto &index=l.joint[u.n];
                if(index.empty()) continue;
                for(int bit:{0,1}) {
                    Word t=u.truth^(bit?mask(u.n):0);
                    if(index.count(t)) roots[u.leaf].emplace_back(t,2*i+bit);
                }
            }
        }
        // Ascending leaf order makes disjoint pack choices deterministic.
        vector<const Pins *> keys;
        for(auto &[leaf,group]:roots) if(group.size()>=2) keys.push_back(&leaf);
        sort(keys.begin(),keys.end(),[](auto a,auto b){return *a<*b;});
        for(auto key:keys) {
            auto &leaf=*key;
            int n=count_if(leaf.begin(),leaf.end(),[](int a){return a!=0;});
            auto &group=roots.at(leaf);
            auto &index=l.joint[n];
            set<Word> seen;
            for(auto [t,_]:group) {
                if(!seen.insert(t).second) continue;
                for(auto &joint:index.at(t)) {
                    auto &m=joint.match;
                    auto &ports=l.outputs[l.cells[m.c].physical];
                    Bundle bundle{};
                    for(size_t j=0;j<ports.size();++j) {
                        Word y=joint.truth[j];
                        if(y!=t && seen.count(y)) {bundle.drives.clear(); break;}
                        auto p=find_if(group.begin(),group.end(),[&](auto &a){return a.first==y;});
                        if(p==group.end()) continue;
                        if(none_of(bundle.drives.begin(),bundle.drives.end(),
                                   [&](auto &v){return v.first==p->second;}))
                            bundle.drives.emplace_back(p->second,ports[j]);
                    }
                    if(bundle.drives.size()<2) continue;
                    for(int j=0;j<n;++j) {
                        int p=m.perm[j];
                        bundle.args[j]=2*leaf[p]+((m.phase>>p)&1);
                    }
                    bundles.push_back(move(bundle));
                }
            }
        }
    }
    // Select joint covers only when two or more outputs would otherwise be
    // built separately. All their leaves precede every replaced root.
    void pack(const Policy &policy) {
        if(bundles.empty() || policy.cuts<K) return;
        fill(live.begin(),live.end(),0);
        for(int v:d.roots) ++live[v];
        auto mark=[&](int v) {
            auto &g=dp[v].gate;
            if(!live[v] || g.c<0) return;
            for(int k=0;k<l.cells[g.c].n;++k) ++live[g.args[k]];
        };
        for(int i=d.n-1;i>0;--i) {
            int a=2*i;
            if(dp[a+1].gate.args[0]==a) ++a;
            mark(a); mark(a^1);
        }
        vector<pair<double,int>> choices;
        for(int j=0;j<int(bundles.size());++j) {
            Bundle &b=bundles[j];
            b.owner=0;
            auto &cell=l.cells[b.drives.front().second];
            double gain=-cell.area/l.areaUnit, arrival=0;
            int outputs=0;
            for(int k=0;k<cell.n;++k) {
                int a=b.args[k];
                gain-=dp[a].flow/refs[a];
                arrival=max(arrival,dp[a].delay);
            }
            for(auto [v,c]:b.drives) if(live[v]) {
                gain+=dp[v].flow+policy.delayWeight*(dp[v].delay-arrival-l.cells[c].delay/l.timeUnit);
                ++outputs;
            }
            if(outputs>=2 && gain>=0) choices.emplace_back(-gain,j);
        }
        sort(choices.begin(),choices.end());
        for(auto [gain,j]:choices) {
            auto &b=bundles[j];
            int n=0;
            for(auto [v,c]:b.drives) n+=live[v] && !dp[v].gate.owner;
            if(n<2) continue;
            for(auto [v,c]:b.drives) if(live[v] && !dp[v].gate.owner)
                dp[v].gate={c,b.args,j+1};
        }
    }
    // Truth check against the original graph, independent of the mapping DP.
    Word table(int a,const Pins &leaf,int n,int depth=0) const {
        if(depth>64) {overflow=true;return 0;}
        if(a<2) return a?mask(n):0;
        if(a&1) {
            return mask(n)^table(a^1,leaf,n,depth);
        }
        for(int j=0;j<n;++j) if(leaf[j]==a/2) {
            return columns[j]&mask(n);
        }
        if(a/2<=d.ni) throw runtime_error("incomplete cover");
        auto &m=memo[a/2];
        if(m.first==traversal) return m.second;
        if(imported) {
            const auto &g=referenceGates[a];
            const auto &c=l.cells[g.c];
            array<Word,W> vars{};
            for(int j=0;j<c.n;++j)
                vars[j]=table(g.args[j],leaf,n,depth+1);
            Word word=0;
            for(int i=0;i<(1<<n);++i) {
                int index=0;
                for(int j=0;j<c.n;++j) index|=((vars[j]>>i)&1)<<j;
                word|=((c.truth>>index)&1)<<i;
            }
            m={traversal,word};
            return word;
        }
        auto e=d.edge[a/2];
        Word left=table(e[0],leaf,n,depth+1);
        Word right=table(e[1],leaf,n,depth+1);
        m={traversal,left&right};
        return m.second;
    }
    // Reconstruct a cut from the immutable AIG. Boundary inputs are actual
    // mapped signals, so their polarities are included in the assignment.
    bool reference(int root,const Pins &args,int n,Word &result) const {
        if(n<1 || n>W) return false;
        Pins leaf{};
        int phase=0;
        for(int i=0;i<n;++i) {
            int a=args[i];
            if(a<2 || a/2>=root/2 || d.net[a].aux) return false;
            leaf[i]=a/2;
            for(int j=0;j<i;++j) if(leaf[j]==leaf[i]) return false;
            phase|=(a&1)<<i;
        }
        ++traversal; overflow=false;
        try {
            result=complementInputs(table(root,leaf,n),phase);
        } catch(const runtime_error &) {return false;}
        return !overflow;
    }
    // A rewritten root and all of its auxiliary gates form a single cut.
    // Auxiliary IDs are wire slots only. Never assume they name a reference
    // function, even if their numeric suffix used to identify one.
    void verifyAux(int root) const {
        const Gate &g=d.net[root];
        const Cell &c=l.cells[g.c];
        int n=0;
        Pins leaf{};
        auto index=[&](int a) {
            int i=0;
            while(i<n && leaf[i]!=a) ++i;
            if(i==n) {
                need(n<W,"rewritten support exceeds truth width");
                leaf[n++]=a;
            }
            return i;
        };
        array<Word,W> words{};
        for(int p=0;p<c.n;++p) {
            int a=g.args[p];
            auto &h=d.net[a];
            if(!h.aux) words[p]=columns[index(a)];
            else {
                auto &f=l.cells[h.c];
                Pins at{};
                for(int j=0;j<f.n;++j) {
                    need(!d.net[h.args[j]].aux,"nested rewrite helper");
                    at[j]=index(h.args[j]);
                }
                for(int i=0;i<64;++i) {
                    int u=0;
                    for(int j=0;j<f.n;++j) u|=((i>>at[j])&1)<<j;
                    words[p]|=((f.truth>>u)&1)<<i;
                }
            }
        }
        Word expected=0,actual=0;
        need(reference(root,leaf,n,expected),"invalid rewritten boundary");
        for(int i=0;i<(1<<n);++i) {
            int u=0;
            for(int p=0;p<c.n;++p) u|=((words[p]>>i)&1)<<p;
            actual|=((c.truth>>u)&1)<<i;
        }
        need(actual==expected,"rewritten cut truth mismatch");
    }
    void verify() const {
        for(int v:d.ports) need(!d.net[v].aux,"rewrite helper at primary output");
        vector<unsigned char> ready(d.net.size());
        ready[0]=ready[1]=1;
        for(int i=1;i<=d.ni;++i) ready[2*i]=1;
        for(int v:d.order) {
            auto &g=d.net[v];
            auto &c=l.cells[g.c];
            need(!ready[v],"duplicate wire");
            for(int j=0;j<c.n;++j)
                need(ready.at(g.args[j]),"missing or non-causal predecessor");
            ready[v]=1;
            if(v>=2*d.n) {
                // Check each pad, including tied-input inverters, against its
                // predecessor's proven literal. All endpoints are checked below.
                int a=g.args[0];
                for(int j=1;j<c.n;++j) need(g.args[j]==a,"mixed pad input");
                int from=a>=2*d.n?d.padHint.at(a-2*d.n):a;
                int expected=d.padHint.at(v-2*d.n);
                need((expected>>1)==(from>>1) &&
                     int(c.truth&1)==(from^expected) &&
                     int(c.truth>>((1<<c.n)-1))!=int(c.truth&1),"invalid pad polarity");
                continue;
            }
            if(g.aux) continue;
            if(any_of(g.args.begin(),g.args.begin()+c.n,[&](int a){return d.net[a].aux;})) {
                verifyAux(v);
                continue;
            }
            if(imported) {
                auto &original=referenceGates[v];
                auto &prev=l.cells[original.c];
                if(g.args==original.args && c.group==prev.group) continue;
                // Collapse duplicate pins and constants before comparing the
                // emitted cell with the entire reference DAG below the cut.
                int n=0; Pins leaf{};
                for(int k=0;k<c.n;++k) {
                    int a=g.args[k];
                    if(a<2) continue;
                    need(!(a&1) && a<v,"invalid imported literal");
                    if(find(leaf.begin(),leaf.begin()+n,a/2)==leaf.begin()+n)
                        leaf[n++]=a/2;
                }
                Word actual=0;
                for(int i=0;i<(1<<n);++i) {
                    int arg=0;
                    for(int k=0;k<c.n;++k) {
                        int a=g.args[k];
                        int j=int(find(leaf.begin(),leaf.begin()+n,a/2)-leaf.begin());
                        arg|=(a<2?a:((i>>j)&1))<<k;
                    }
                    actual|=((c.truth>>arg)&1)<<i;
                }
                ++traversal; overflow=false;
                need(table(v,leaf,n)==actual && !overflow,"imported cut truth mismatch");
                continue;
            }
            if(g.args[0]/2==v/2) {
                for(int j=0;j<c.n;++j) need(g.args[j]==(v^1),"bad phase conversion");
                need((c.truth&1) && !(c.truth>>((1<<c.n)-1)),"invalid inversion");
                continue;
            }
            Pins leaf{};
            Word t=0;
            for(int j=0;j<c.n;++j) {
                leaf[j]=g.args[j]/2;
                need(leaf[j]<v/2,"non-causal mapping");
            }
            for(int word=0;word<(1<<c.n);++word) {
                int arg=0;
                for(int j=0;j<c.n;++j) arg|=(((word>>j)^g.args[j])&1)<<j;
                t|=((c.truth>>arg)&1)<<word;
            }
            ++traversal; overflow=false;
            need(t==table(v,leaf,c.n) && !overflow,"truth mismatch");
        }
        for(int j=0;j<d.no;++j) {
            int v=d.ports[j];
            need(ready.at(v) && (v>=2*d.n?d.padHint.at(v-2*d.n):v)==d.roots[j],
                 "incorrect output binding");
        }
    }
    void cover(const Policy &policy) {
        for(int i=1;i<d.n;++i) {
            int base=2*i;
            dp[base]=dp[base+1]=Score{};
            if(i<=d.ni) {
                dp[base]={0,0,0,{}};
            } else {
                auto &set=cuts[i];
                for(int k=1;k<min(policy.cuts,set.size);++k) {
                    auto &u=set.a[k];
                    for(int polarity=0;polarity<2;++polarity) {
                        auto &best=dp[base+polarity];
                        auto &index=l.functions[u.n];
                        auto found=index.find(u.truth^(polarity?mask(u.n):0));
                        if(found==index.end()) continue;
                        for(auto &m:found->second) {
                            auto &c=l.cells[m.c];
                            double delay=0,flow=c.area/l.areaUnit;
                            Pins pins{};
                            for(int a=0;a<c.n;++a) {
                                int p=m.perm[a],w=u.leaf[p]*2+((m.phase>>p)&1);
                                pins[a]=w;
                                delay=max(delay,dp[w].delay);
                                flow+=dp[w].flow/refs[w];
                            }
                            delay+=c.delay/l.timeUnit;
                            double cost=flow+policy.delayWeight*delay;
                            if(cost<best.cost) best={delay,flow,cost,{m.c,pins}};
                        }
                    }
                }
            }
            // A polarity can be constructed from the cheaper opposite cover.
            int a=dp[base].cost<=dp[base+1].cost ? base:base+1;
            auto &from=dp[a], &to=dp[a^1];
            if(!(from.cost<inf)) throw runtime_error("library cannot cover AND in either polarity");
            const auto &inv=l.cells[l.inv];
            double flow=from.flow+inv.area/l.areaUnit, delay=from.delay+inv.delay/l.timeUnit;
            double cost=flow+policy.delayWeight*delay;
            if(cost<to.cost) {
                Pins pins{}; pins.fill(a);
                to={delay,flow,cost,{l.inv,pins}};
            }
        }
        pack(policy);
        fill(live.begin(),live.end(),0);
        fill(load.begin(),load.end(),0);
        for(int i=0;i<d.no;++i) {
            ++live[d.roots[i]];
            load[d.roots[i]]+=s.outLoad[i];
        }
        d.order.clear();
        auto demand=[&](int v) {
            if(!live[v] || dp[v].gate.c<0) return;
            Gate g=dp[v].gate;
            auto &small=l.cells[g.c];
            // Pick a drive from the exact function family, using the actual live load.
            auto &family=l.sizes[small.group];
            double target=load[v]*policy.sizeFactor;
            double best=inf;
            if(g.owner) {
                auto &b=bundles[g.owner-1];
                g.owner=b.owner;
                if(!b.owner) b.owner=v;
            } else for(int k:family) {
                auto &c=l.cells[k];
                double cap=max(1e-15,c.maxCap);
                double effort=target/max(c.pinCap,0.2*l.capUnit);
                double score=(load[v]>cap ? 100+load[v]/cap:0)
                    +c.area/small.area + 0.1*effort + policy.sizeFactor*c.delay/l.timeUnit*0.06;
                if(score<best) { g.c=k; best=score; }
            }
            const auto &chosen=l.cells[g.c];
            d.net[v]=g;
            d.order.push_back(v);
            if(g.owner) return;
            for(int a=0;a<chosen.n;++a) {
                int w=g.args[a];
                ++live[w];
                double pin=0;
                for(auto &view:chosen.view) pin=max(pin,view.cap[a]);
                load[w]+=pin;
            }
        };
        for(int i=d.n-1;i>0;--i) {
            int a=2*i;
            if(dp[a+1].gate.args[0]==a) ++a;
            demand(a); demand(a^1);
        }
        reverse(d.order.begin(),d.order.end());
        for(int a=2*d.n;a<int(d.net.size());++a) d.order.push_back(a);
        for(int a=2;a<2*d.n;++a) {
            double used=double(max(live[a],1));
            refs[a]=max(1., used*policy.reuse+(1-policy.reuse)*d.fan[a/2]);
        }
    }
};

struct Point {
    double time,slew;
    int before;
};
struct State {
    Point late[2],early[2];
    double load=0;
    int fan=0;
};
// Dedicated delay branches for unbuffered PI-to-PO paths. Try a uniform
// chain of real identity cells or pairs of tied inverters. Screen both
// edges at every corner, including the actual receiving input loads.
static void repairBypass(Design &d,const Library &lib,const Sdc &s) {
    using Key=tuple<double,double,double,double,double,double>;
    map<Key,vector<int>> cache;
    for(int port=0;port<d.no;++port) {
        int src=d.ports[port];
        if(src<2 || src>2*d.ni || (src&1)) continue;
        int i=src/2-1;
        if(s.inLo[i]+s.outLo[port]>=s.hold) continue;
        Key key{s.inLo[i],s.inHi[i],s.inSlew[i],s.outLo[port],s.outHi[port],s.outLoad[port]};
        auto [it,build]=cache.emplace(key,vector<int>{});
        auto &chosen=it->second;
        double bestArea=inf,bestTime=inf;
        if(build) for(int id=0;id<int(lib.cells.size());++id) {
            const auto &c=lib.cells[id];
            if(lib.outputs[c.physical].size()!=1) continue;
            int invert=int(c.truth&1);
            if(int(c.truth>>((1<<c.n)-1))==invert) continue;
            // Prefer real unary cells. Allow NAND-only and NOR-only bases.
            if(c.n!=1 && id!=lib.inv) continue;
            int stride=1+invert;
            for(int depth=stride;depth<=16 && depth*c.area<=bestArea;depth+=stride) {
                double worst=0;
                bool valid=true;
                for(const auto &v:c.view) {
                    double tap=accumulate(v.cap,v.cap+c.n,0.);
                    State prev;
                    for(int edge:{0,1}) {
                        prev.late[edge]={s.inHi[i],s.inSlew[i],-1};
                        prev.early[edge]={s.inLo[i],s.inSlew[i],-1};
                    }
                    int extra=0;
                    for(int k=1;k<=depth && valid;++k) {
                        double load=k==depth?s.outLoad[port]:tap;
                        if(load>min(s.maxCap,v.maxCap) ||
                           (k==depth?1:c.n)>min(s.maxFan,v.maxFan)) {valid=false;break;}
                        State next;
                        for(int edge:{0,1}) {
                            Point &hi=next.late[edge], &lo=next.early[edge];
                            hi={-inf,0,-1}; lo={inf,0,-1};
                            for(const auto &arc:v.arcs) for(int b:{0,1}) {
                                if(arc.sense && ((arc.sense>0)!=(edge==b))) continue;
                                const auto &a=prev.late[b], &e=prev.early[b];
                                double high=a.time+arc.delay[edge].at(a.slew,load,extra);
                                double low=e.time+arc.delay[edge].at(e.slew,load,extra);
                                if(high>hi.time) hi={high,arc.slew[edge].at(a.slew,load,extra),-1};
                                if(low<lo.time) lo={low,arc.slew[edge].at(e.slew,load,extra),-1};
                            }
                            if(hi.time<=-inf || lo.time>=inf ||
                               max(hi.slew,lo.slew)>min(s.maxSlew,v.maxSlew) ||
                               hi.time>s.period-s.setup-s.outHi[port] ||
                               (k==depth && lo.time+s.outLo[port]<s.hold))
                                valid=false;
                            worst=max(worst,hi.time);
                        }
                        prev=next;
                    }
                    if(!valid) break;
                }
                if(valid) {
                    if(depth*c.area<bestArea || worst<bestTime) {
                        bestArea=depth*c.area; bestTime=worst;
                        chosen.assign(depth,id);
                    }
                    break;
                }
            }
        }
        int literal=src;
        for(int id:chosen) {
            Gate g; g.c=id; g.args.fill(d.ports[port]);
            literal^=int(lib.cells[id].truth&1);
            d.ports[port]=int(d.net.size());
            d.order.push_back(d.ports[port]);
            d.padHint.push_back(literal);
            d.net.push_back(g);
        }
    }
}
struct Endpoint {
    double wns=inf,tns=0;
    int port=-1,edge=-1,active=0,failing=0;
    void add(double s,int p,int e) {
        ++active;
        if(s<wns) {wns=s;port=p;edge=e;}
        if(s<0) {tns+=s;++failing;}
    }
};
struct Metrics {
    double area=0,slack=inf,hold=inf,worst=0;
    int drc=0;
    string timing;
    bool dominates(const Metrics &x) const {
        if(drc!=x.drc) return drc<x.drc;
        double a=min(hold,0.), b=min(x.hold,0.);
        if(a!=b) return a>b;
        return area<=x.area && worst<=x.worst;
    }
};
class Sta {
    const Design &d;
    const Library &l;
    const Sdc &s;
    vector<State> q;
    string trace(const Endpoint &ep,bool hold) const {
        vector<int> path;
        if(ep.port>=0) {
            int cur=2*d.ports[ep.port]+ep.edge;
            while(cur>=0) {
                path.push_back(cur);
                auto &state=q[cur/2];
                cur=(hold?state.early:state.late)[cur&1].before;
            }
        }
        reverse(path.begin(),path.end());
        ostringstream out;
        out<<setprecision(14)<<"[";
        double previous=0;
        for(int cur:path) {
            int a=cur/2;
            auto &state=q[a];
            auto &v=(hold?state.early:state.late)[cur&1];
            bool in=(a<=2*d.ni && !(a&1));
            if(cur!=path.front()) out<<",";
            else previous=v.time;
            out<<"{\"net_id\":"<<a<<",\"edge\":\""<<(cur&1?"fall":"rise")
               <<"\",\"arrival_ns\":"<<v.time<<",\"increment_ns\":"<<v.time-previous
               <<",\"slew_ns\":"<<v.slew<<",\"load_pf\":"<<state.load
               <<",\"instance\":\""<<(in?d.name(a):d.instance(a))
               <<"\",\"output_pin\":\""<<(in?"":l.cells[d.net[a].c].output)
               <<"\",\"cell\":\""<<(in?"input":l.cells[d.net[a].c].name)<<"\"}";
            previous=v.time;
        }
        out<<"]";
        return out.str();
    }
public:
    vector<int> hot;
    vector<double> arrival;
    Sta(const Design &d,const Library &l,const Sdc &s):d(d),l(l),s(s),q(d.net.size()){}
    Metrics run(bool detail) {
        Metrics r;
        hot.clear();
        int logic=0,multi=0,wide=0;
        for(int a:d.order) if(!d.net[a].owner) {
            auto &cell=l.cells[d.net[a].c];
            r.area+=cell.area;
            ++logic;
            multi+=l.outputs[cell.physical].size()>1;
            wide+=cell.n>4;
        }
        ostringstream out;
        out<<setprecision(14)<<"{\"source\":\"Liberty NLDM\",\"corners\":[";
        string critical,hold,highPath,lowPath,highName,lowName;
        for(size_t corner=0;corner<l.corners.size();++corner) {
            int badCap=0,badSlew=0,badFan=0,extra=0,driven=0;
            for(int a:d.order) {q[a].load=0;q[a].fan=0;}
            for(int i=0;i<d.ni;++i) {
                auto &z=q[2*i+2];
                z.load=0;z.fan=0;
                for(int k:{0,1}) {
                    z.late[k]={s.inHi[i],s.inSlew[i],-1};
                    z.early[k]={s.inLo[i],s.inSlew[i],-1};
                }
            }
            for(int a:d.order) {
                auto &g=d.net[a];
                if(g.owner) continue;
                auto &c=l.cells[g.c];
                auto &v=c.view[corner];
                for(int j=0;j<c.n;++j) {
                    auto &z=q[g.args[j]];
                    ++z.fan; z.load+=v.cap[j];
                }
            }
            for(int j=0;j<d.no;++j) {
                auto &z=q[d.ports[j]];
                ++z.fan;z.load+=s.outLoad[j];
            }
            for(int a:d.order) {
                auto &z=q[a];
                if(!z.fan) continue;  // Explicit open outputs have no endpoint or load.
                ++driven;
                auto &g=d.net[a];
                auto &v=l.cells[g.c].view[corner];
                for(int r:{0,1}) {
                    z.late[r]={-inf,0,-1};
                    z.early[r]={inf,0,-1};
                }
                for(auto &arc:v.arcs) {
                    int src=g.args[arc.pin];
                    if(src<2) continue;
                    auto &p=q[src];
                    for(int r:{0,1}) {
                        int first=arc.sense==0 ? 0 : (arc.sense>0?r:1-r);
                        int last=arc.sense==0 ? 1:first;
                        for(int b=first;b<=last;++b) {
                            auto &high=p.late[b], &low=p.early[b];
                            if(high.time<=-inf) continue;
                            double hi=high.time+arc.delay[r].at(high.slew,z.load,extra);
                            double lo=low.time+arc.delay[r].at(low.slew,z.load,extra);
                            if(hi>z.late[r].time) {
                                double t=arc.slew[r].at(high.slew,z.load,extra);
                                z.late[r]={hi,t,2*src+b};
                            }
                            if(lo<z.early[r].time) {
                                double t=arc.slew[r].at(low.slew,z.load,extra);
                                z.early[r]={lo,t,2*src+b};
                            }
                        }
                    }
                }
                badCap+=z.load>min(s.maxCap,v.maxCap);
                badFan+=z.fan>min(s.maxFan,v.maxFan);
                badSlew+=max(z.late[0].slew,z.late[1].slew)>min(s.maxSlew,v.maxSlew);
            }
            Endpoint su,ho;
            for(int j=0;j<d.no;++j) {
                if(d.ports[j]<2) continue;
                auto &z=q[d.ports[j]];
                int h=z.late[1].time>z.late[0].time, b=z.early[1].time<z.early[0].time;
                if(z.late[h].time<=-inf) continue;
                su.add(s.period-s.setup-s.outHi[j]-z.late[h].time,j,h);
                ho.add(z.early[b].time+s.outLo[j]-s.hold,j,b);
            }
            if(!su.active) {su.wns=s.budget();ho.wns=0;}
            r.drc+=badCap+badFan+badSlew;
            if(!detail && su.wns<r.slack) {
                hot.clear();
                if(su.port>=0) {
                    int cur=2*d.ports[su.port]+su.edge;
                    while(cur>=0) {
                        hot.push_back(cur/2);
                        cur=q[cur/2].late[cur&1].before;
                    }
                    reverse(hot.begin(),hot.end());
                }
                arrival.resize(d.net.size());
                for(int v:hot) arrival[v]=max(q[v].late[0].time,q[v].late[1].time);
                for(int v:d.order)
                    arrival[v]=max(q[v].late[0].time,q[v].late[1].time);
                for(int i=1;i<=d.ni;++i) arrival[2*i]=s.inHi[i-1];
            }
            if(detail) {
                if(corner) out<<",";
                out<<"{\"corner\":\""<<l.corners[corner]<<"\",\"delay_ns\":"<<s.budget()-su.wns
                   <<",\"setup_slack_ns\":"<<su.wns<<",\"hold_slack_ns\":"<<ho.wns
                   <<",\"setup_active\":"<<su.active<<",\"hold_active\":"<<ho.active
                   <<",\"setup_failing\":"<<su.failing<<",\"hold_failing\":"<<ho.failing
                   <<",\"setup_tns_ns\":"<<su.tns<<",\"hold_tns_ns\":"<<ho.tns
                   <<",\"setup_inactive\":"<<d.no-su.active<<",\"hold_inactive\":"<<d.no-ho.active
                   <<",\"logic\":"<<logic<<",\"driven_outputs\":"<<driven
                   <<",\"wide_cells\":"<<wide<<",\"multi_output_cells\":"<<multi
                   <<",\"cap\":"<<badCap
                   <<",\"slew\":"<<badSlew<<",\"fanout\":"<<badFan<<",\"extrapolations\":"<<extra<<"}";
                if(su.wns<r.slack) {
                    critical=l.corners[corner]; highPath=trace(su,false);
                    if(su.port>=0) highName=d.outputs[su.port];
                }
                if(ho.wns<r.hold) {
                    hold=l.corners[corner]; lowPath=trace(ho,true);
                    if(ho.port>=0) lowName=d.outputs[ho.port];
                }
            }
            r.slack=min(r.slack,su.wns); r.hold=min(r.hold,ho.wns);
        }
        r.worst=s.budget()-r.slack;
        if(detail) {
            out<<"],\"critical_corner\":\""<<critical<<"\",\"hold_corner\":\""<<hold
                <<"\",\"endpoint\":\""<<highName<<"\",\"hold_endpoint\":\""<<lowName
                <<"\",\"critical_path\":"<<highPath<<",\"hold_path\":"<<lowPath<<"}";
            r.timing=out.str();
        }
        return r;
    }
};

#include "techrewrite.h"
#include "techrecover.h"
#include "techsearch.h"

struct Row {
    Metrics m;
    string action,path;
    string source="cover", attempt="cover";
    int parent=0, edits=0, depth=0, pads=0;
    int verified=0;
    double reward=0;
    void print(const Sdc &s) const {
        cout<<setprecision(14)<<"{\"file\":\""<<path<<"\",\"area\":"<<m.area
            <<",\"worst\":"<<m.worst<<",\"period\":"<<s.period<<",\"slack\":"<<m.slack
            <<",\"hold\":"<<m.hold<<",\"drc\":"<<m.drc<<",\"cuts_checked\":"<<verified
            <<",\"operator\":\""<<source<<"\",\"attempt\":\""<<attempt
            <<"\",\"edits\":"<<edits<<",\"parent_step\":"<<parent
            <<",\"edit_depth\":"<<depth<<",\"hold_pads\":"<<pads
            <<",\"mode\":\""<<action<<"\",\"action\":\""<<action<<"\",\"reward\":"<<reward;
        if(!m.timing.empty()) cout<<",\"timing\":"<<m.timing;
        cout<<"}\n";
    }
};

struct Bandit {
    struct Arm {string name; Policy p; int count=0; double reward=0;};
    vector<Arm> arms{
        {"area",{0.,0.,0.6,K}}, {"balanced",{0.65,0.45,0.7,K}},
        {"speed",{20.,1.5,0.5,K}}, {"drive",{1.2,4.,0.4,K}},
        {"sharing",{0.2,0.3,1.,K}}, {"compact",{0.05,0.05,0.,3}}
    };
    int pick(int step, unsigned seed, bool compete) const {
        if(!compete) return 1;
        int best=0;
        double bestScore=-inf;
        for(int j=0;j<int(arms.size());++j) {
            int index=(seed+j)%arms.size();
            auto &a=arms[index];
            if(!a.count) return index;
            double score=a.reward/(a.count+1)+sqrt(1.6*log(step+2)/(a.count+1));
            if(score>bestScore) {bestScore=score;best=index;}
        }
        return best;
    }
};
} // namespace

int main(int argc,char **argv) {
    try {
        need(argc==9 || argc==15,"usage: techmap map|refine|sta dag lib params out steps seed variant [six priors]");
        bool sta=string(argv[1])=="sta",refine=string(argv[1])=="refine";
        need(sta || refine || string(argv[1])=="map","invalid operation");
        Library lib(argv[3]);
        Design design(argv[2],lib,sta||refine);
        Sdc sdc(argv[4],design);
        if(!sta && !design.ng && all_of(design.ports.begin(),design.ports.end(),
            [](int a){return a<2 || !(a&1);})) refine=true;
        if(!sta) {
            lib.catalogue(!refine);
            if(refine) design.inst.clear();
            repairBypass(design,lib,sdc);
        }
        Sta evaluate(design,lib,sdc);
        if(sta) {
            Row row;
            row.m=evaluate.run(true);
            row.action="sta";
            row.print(sdc);
            return 0;
        }
        Mapper mapper(design,lib,sdc,refine);
        Bandit bandit;
        if(argc==15) for(int i=0;i<6;++i) {
            double p=stod(argv[9+i]);
            need(isfinite(p) && abs(p)<=1,"invalid arm prior");
            bandit.arms[i].reward=p;
        }
        const int steps=stoi(argv[6]);
        const unsigned seed=unsigned(stoull(argv[7]));
        const string variant=argv[8];
        const bool compete=variant!="no_compete" && variant!="no_both";
        need(variant=="full" || variant=="no_compete" || variant=="no_critical" ||
             variant=="no_sharing" || variant=="no_recovery" || variant=="no_both",
             "unknown mapping variant");
        Portfolio search(lib,variant);
        TechRewrite rewrite(mapper);
        AreaRecovery recovery(mapper);
        const char *operators[]={"cover","critical","sharing","recovery"};
        int covers=0;
        vector<Row> rows;
        vector<int> front;
        double refTime=0,refArea=0;
        for(int step=0;step<steps;++step) {
            for(int v:design.order) if(design.net[v].aux) design.net[v]=Gate{};
            Row row;
            row.pads=int(design.padHint.size());
            auto op=refine?search.refine(step):search.propose(step);
            row.attempt=operators[op];
            int choice=-1;
            if(op!=Portfolio::COVER) {
                const auto visit=search.tracks[op].calls;
                const unsigned salt=seed+unsigned(visit);
                auto edit=[&](const SearchPoint &base,int depth) {
                    base.restore(design);
                    if(op==Portfolio::CRITICAL)
                        row.edits=rewrite.critical(base.path,base.late,salt);
                    if(op==Portfolio::SHARE)
                        row.edits=rewrite.sharing(base.path,base.late,salt);
                    if(op==Portfolio::RECOVER)
                        row.edits=recovery.run(sdc.period,visit%4==2 ? 1:2);
                    if(row.edits) {
                        row.parent=base.step+1;
                        row.depth=depth;
                        row.source=operators[op];
                        choice=base.arm;
                    }
                };
                if(search.extend(op,refine)) edit(search.child,search.depth+1);
                if(!row.edits) edit(search.parent(op),1);
            }
            if(choice<0 && refine) {
                if(step) search.current.restore(design);
                choice=1;
            } else if(choice<0) {
                // An empty edit does not consume a trial. Spend the slot on
                // an ordinary mapping instead. The schedule records both.
                choice=bandit.pick(covers++,seed,compete);
                auto &a=bandit.arms[choice];
                Policy p=a.p;
                double variation=a.count?exp2((fmod(a.count*0.61803398875+seed*0.123,1.)-0.5)*5.):1.;
                p.delayWeight*=variation;
                p.sizeFactor/=sqrt(variation);
                mapper.cover(p);
            }
            auto &arm=bandit.arms[choice];
            row.action=arm.name;
            // No unverified edit enters either the candidate archive or the
            // next generation. Check against the immutable input, not a sibling.
            if(row.edits || refine) {
                mapper.verify();
                row.verified=int(design.order.size());
            }
            row.m=evaluate.run(false);
            auto &m=row.m;
            if(!step) {
                refTime=max(lib.timeUnit,abs(m.worst));
                refArea=max(lib.areaUnit,m.area);
            }
            // Normalize penalties by observed time/area, not a fixed process.
            double value=log(max(m.area,lib.areaUnit)/refArea)
                    +0.4*log(max(m.worst,lib.timeUnit)/refTime)
                    +min(2.,max(0.,-m.slack)/refTime)
                    +min(2.,max(0.,-m.hold)/lib.timeUnit)
                    +0.15*log1p(m.drc);
            row.reward=-tanh(value);
            double gain=step ? search.improvement(m,search.feasible.score):0;
            if(step>=8 && compete)
                row.reward=0.45*row.reward+0.35*gain+0.20*search.improvement(m,search.fast.score);
            search.update(op,(op!=Portfolio::COVER && !row.edits) ? -0.2:gain);
            if(!row.edits) {
                arm.reward+=row.reward;
                ++arm.count;
                search.remember(design,evaluate,step,choice,m);
            } else search.rememberEdit(design,evaluate,step,choice,m,
                                       rows.at(row.parent-1).m,op,row.depth);
            bool keep=none_of(front.begin(),front.end(),[&](int j){return rows[j].m.dominates(m);});
            if(keep) {
                front.erase(remove_if(front.begin(),front.end(),[&](int j) {
                    if(!m.dominates(rows[j].m)) return false;
                    rows[j].path.clear(); rows[j].m.timing.clear();
                    return true;
                }),front.end());
                if(!row.edits && !refine) mapper.verify();
                row.verified=int(design.order.size());
                m=evaluate.run(true);
                row.path="cut-"+to_string(step)+".v";
                design.write(string(argv[5])+"/"+row.path,lib);
                front.push_back(step);
            }
            rows.push_back(move(row));
        }
        for(auto &row:rows) row.print(sdc);
        return 0;
    } catch(const exception &e) {
        cerr<<e.what()<<"\n";
        return 2;
    }
}
