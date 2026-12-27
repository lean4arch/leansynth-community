// Timing-guided local restructuring of the selected physical cover.
// Included in the private namespace of techmap.cpp, after Sta.
struct TechRewrite {
    Mapper &mapper;
    Design &d;
    const Library &l;
    explicit TechRewrite(Mapper &m):mapper(m),d(m.d),l(m.l) {}

    int critical(const vector<int> &path,const vector<double> &arrival,unsigned seed) {
        return run(path,arrival,seed,false);
    }
    int sharing(const vector<int> &path,const vector<double> &arrival,unsigned seed) {
        return run(path,arrival,seed,true);
    }

private:
    struct Window {
        int root=0, nm=0, n=0;
        array<int,2> mid{};
        Pins pins{};
        Word truth=0;
        double delay=0, area=0;
        bool contains(int v) const {
            return v && (v==root || v==mid[0] || v==mid[1]);
        }
    };
    struct Plan {
        Window w;
        Gate join, part[2];
        int count=0;
        double gain=0, speed=0;
    };
    struct Key {
        int id;
        Pins args;
        bool operator==(const Key &k) const {return id==k.id && args==k.args;}
    };
    struct Hash {
        size_t operator()(const Key &k) const {
            size_t h=k.id;
            for(int a:k.args) h=(h^unsigned(a))*16777619u;
            return h;
        }
    };

    // Scratch is linear in the number of wire slots. Only selected gates and
    // the ordered list of live wire IDs are edited, never the AIG or mapper DP.
    vector<int> pos;
    vector<unsigned char> uses, busy, near;
    const vector<double> *arr=nullptr;
    double at(int a) const {
        double v=size_t(a)<arr->size()?(*arr)[a]:0.;
        return isfinite(v) && abs(v)<inf/2?v:0.;
    }
    const Cell &cell(int v) const {return l.cells[d.net[v].c];}
    bool regular(int v) const {
        if(v<2 || v>=2*d.n || !pos[v] || busy[v]) return false;
        auto &g=d.net[v];
        if(g.aux || g.owner || l.outputs[cell(v).physical].size()!=1) return false;
        for(int j=0;j<cell(v).n;++j) if(d.net[g.args[j]].aux) return false;
        return true;
    }
    bool internal(int v) const {return v/2>d.ni && uses[v]==1 && regular(v);}

    // Inputs in a window are actual physical signals in sorted order. An
    // input shared outside the cut remains a leaf. No external tap is removed.
    bool window(int root,int a,int b,Window &w) const {
        w.root=root; w.mid={a,b}; w.nm=b?2:1;
        for(int v:{root,a,b}) if(v) {
            const Cell &c=cell(v);
            w.area+=c.area;
            for(int p=0;p<c.n;++p) {
                int arg=d.net[v].args[p];
                if(w.contains(arg)) continue;
                if(find(w.pins.begin(),w.pins.begin()+w.n,arg)!=w.pins.begin()+w.n) continue;
                if(w.n==W) return false;
                w.pins[w.n++]=arg;
            }
        }
        if(w.n<2) return false;
        sort(w.pins.begin(),w.pins.begin()+w.n);
        if(!mapper.reference(root,w.pins,w.n,w.truth)) return false;
        w.delay=estimate(root,w);
        return true;
    }
    // Measure alternatives in the same delay model, anchored at the actual
    // arrivals of the selected parent's frontier. The full NLDM pass scores
    // the one resulting candidate, including load changes outside the cone.
    double estimate(int v,const Window &w) const {
        if(!w.contains(v)) return at(v);
        double start=-inf;
        for(int p=0;p<cell(v).n;++p)
            start=max(start,estimate(d.net[v].args[p],w));
        return start+cell(v).delay;
    }
    // Look up a real physical implementation without assuming cell names,
    // pin order or an implicitly free input inversion.
    bool direct(int n,Word t,const Pins &pins,Gate &g) const {
        auto &index=l.functions[n];
        auto found=index.find(t);
        if(found==index.end()) return false;
        for(auto &m:found->second) if(!m.phase) {
            for(int id:l.sizes[l.cells[m.c].group]) {
                if(l.outputs[l.cells[id].physical].size()!=1) continue;
                g=Gate{};
                g.c=id;
                for(int i=0;i<n;++i) g.args[i]=pins[m.perm[i]];
                return true;
            }
        }
        return false;
    }
    // Decompose F(X,Y) = H(G(X),Y). Every cofactor for a fixed Y must
    // be zero, one, G or its complement. Bit zero of H indexes G.
    static bool factor(Word word,int n,int group,int k,Word &g,Word &h) {
        array<Word,32> rows{};
        int x=0,y=0;
        for(int i=0;i<(1<<n);++i) {
            if((word>>i)&1) rows[y]|=Word(1)<<x;
            // Advance the two compact minterm indices on a binary carry.
            int u=i,dx=1,dy=1;
            for(int j=0;j<n;++j,u>>=1) {
                if(group&(1<<j)) {x^=dx;dx<<=1;}
                else {y^=dy;dy<<=1;}
                if(!(u&1)) break;
            }
        }
        Word all=mask(k);
        g=h=0;
        for(int i=0;i<(1<<(n-k));++i) {
            Word f=rows[i];
            if(!f) continue;
            if(f==all) h|=Word(3)<<(2*i);
            else {
                if(!g) g=f;
                if(f!=g && f!=(all^g)) return false;
                h|=Word(f==g?2:1)<<(2*i);
            }
        }
        return g!=0;
    }
    void price(Plan &p) const {
        double arrival[2]={},area=l.cells[p.join.c].area;
        for(int i=0;i<p.count;++i) {
            const auto &g=p.part[i];
            const Cell &c=l.cells[g.c];
            double t=-inf;
            for(int j=0;j<c.n;++j) t=max(t,at(g.args[j]));
            arrival[i]=t+c.delay;
            area+=c.area;
        }
        double t=-inf;
        auto &join=l.cells[p.join.c];
        for(int i=0;i<join.n;++i) {
            int a=p.join.args[i];
            t=max(t,a<0?arrival[-a-1]:at(a));
        }
        p.speed=(p.w.delay-t-join.delay)/l.timeUnit;
        p.gain=(p.w.area-area)/l.areaUnit;
    }

    // Try all support partitions, both intermediate polarities, and a
    // balanced two-branch join where two internal slots are available.
    template<class Emit>
    void alternatives(const Window &w,bool share,Emit emit) const {
        Plan p; p.w=w;
        if(!share && direct(w.n,w.truth,w.pins,p.join)) {
            price(p); emit(p);
        }
        if(w.n<3) return;
        int full=(1<<w.n)-1;
        for(int group=1;group<full;++group) {
            int k=0,r=0;
            Pins x{},y{};
            for(int i=0;i<w.n;++i)
                if(group&(1<<i)) x[k++]=w.pins[i];
                else y[r++]=w.pins[i];
            if(k<2 || k>l.width) continue;
            Word g,h;
            if(!factor(w.truth,w.n,group,k,g,h)) continue;
            for(int phase:{0,1}) {
                Word low=g^(phase?mask(k):0);
                if(!direct(k,low,x,p.part[0])) continue;
                Word top=complementInputs(h,phase);
                Pins args{-1};
                copy(y.begin(),y.begin()+r,args.begin()+1);
                if(direct(r+1,top,args,p.join)) {
                    p.count=1;
                    price(p); emit(p);
                }
                if(share || w.nm<2 || r<2 || group>(full^group)) continue;
                Word other,join;
                if(!factor(top,r+1,(1<<(r+1))-2,r,other,join)) continue;
                for(int flip:{0,1}) {
                    if(!direct(r,other^(flip?mask(r):0),y,p.part[1])) continue;
                    if(!direct(2,complementInputs(join,flip),Pins{-2,-1},p.join)) continue;
                    p.count=2;
                    price(p); emit(p);
                }
            }
        }
    }

    template<class Emit>
    void windows(int v,int preferred,bool share,Emit emit) const {
        if(!regular(v)) return;
        auto &g=d.net[v];
        for(int k=0;k<cell(v).n;++k) {
            int a=g.args[k];
            if((preferred && a!=preferred) || !internal(a)) continue;
            if(find(g.args.begin(),g.args.begin()+k,a)!=g.args.begin()+k) continue;
            Window pair;
            if(window(v,a,0,pair)) alternatives(pair,share,emit);
            if(share) continue;
            for(int j=0;j<cell(a).n;++j) {
                int b=d.net[a].args[j];
                if(!internal(b)) continue;
                Window chain;
                if(window(v,a,b,chain)) alternatives(chain,false,emit);
            }
        }
    }
    bool free(const Plan &p) const {
        return !busy[p.w.root] && !busy[p.w.mid[0]] && !busy[p.w.mid[1]];
    }
    void reserve(const Plan &p) {
        busy[p.w.root]=1;
        for(int j=0;j<p.w.nm;++j) busy[p.w.mid[j]]=2;
    }
    // Assign helpers to the removed single-user slots. Emit each helper once,
    // just before its earliest consumer. Every argument preceded that consumer
    // in the original topological order, including in the two-root case.
    void apply(const vector<pair<Plan,Plan>> &edits) {
        unordered_map<int,array<int,2>> before;
        for(auto &edit:edits) {
            auto &a=edit.first;
            auto &b=edit.second;
            int first=a.w.root;
            if(b.w.root && pos[b.w.root]<pos[first]) first=b.w.root;
            for(int i=0;i<a.count;++i) {
                int slot=a.w.mid[i];
                d.net[slot]=a.part[i];
                d.net[slot].aux=true;
                before[first][i]=slot;
            }
            for(auto p:{&a,&b}) if(p->w.root) {
                Gate gate=p->join;
                for(int j=0;j<l.cells[gate.c].n;++j)
                    if(gate.args[j]<0) gate.args[j]=a.w.mid[-gate.args[j]-1];
                d.net[p->w.root]=gate;
            }
        }
        vector<int> order; order.reserve(d.order.size());
        for(int v:d.order) {
            if(busy[v]==2) continue;
            if(busy[v]) {
                auto i=before.find(v);
                if(i!=before.end()) for(int a:i->second) if(a) order.push_back(a);
            }
            order.push_back(v);
        }
        d.order.swap(order);
    }

    int run(const vector<int> &path,const vector<double> &arrival,unsigned seed,bool share) {
        if(path.empty() || d.order.empty()) return 0;
        arr=&arrival;
        pos.assign(d.net.size(),0); uses.assign(d.net.size(),0);
        busy.assign(d.net.size(),0); near.assign(d.net.size(),0);
        auto use=[&](int a){if(uses[a]<2) ++uses[a];};
        for(int v:d.ports) use(v);
        int rank=0;
        for(int v:d.order) {
            pos[v]=++rank;
            auto &g=d.net[v];
            for(int j=0;j<cell(v).n;++j) {
                int a=g.args[j];
                if(find(g.args.begin(),g.args.begin()+j,a)==g.args.begin()+j) use(a);
            }
        }
        vector<int> roots;
        for(int v:path) if(v>1 && size_t(v)<pos.size() && pos[v]) {
            near[v]=2;
            roots.push_back(v);
            for(int j=0;j<cell(v).n;++j) {
                int a=d.net[v].args[j];
                if(!near[a]) near[a]=1;
            }
        }
        if(roots.empty()) return 0;
        reverse(roots.begin(),roots.end());
        if(share) {
            // Include side cones with a common critical or side input.
            size_t start=seed%d.order.size();
            for(size_t j=0;j<d.order.size() && roots.size()<8192;++j) {
                int v=d.order[(start+j)%d.order.size()];
                if(near[v]==2) continue;
                for(int k=0;k<cell(v).n;++k) if(near[d.net[v].args[k]]) {
                    roots.push_back(v); break;
                }
            }
        }
        const size_t budget=share?4096:1024;
        if(roots.size()>budget) {
            size_t offset=(size_t(seed)*2654435761u)%roots.size();
            rotate(roots.begin(),roots.begin()+offset,roots.end());
            roots.resize(budget);
        }
        unordered_map<Key,Plan,Hash> terms;
        vector<pair<Plan,Plan>> edits;
        const double penalty=0.02*double(1+seed%5);
        for(int v:roots) {
            if(busy[v]) continue;
            double best=1e-10;
            Plan left,right;
            int pred=0;
            if(!share) for(int j=0;j<cell(v).n;++j) {
                int a=d.net[v].args[j];
                if(near[a]==2) pred=a;
            }
            windows(v,pred,share,[&](const Plan &p) {
                if(!share) {
                    double score=p.speed+penalty*min(0.,p.gain);
                    if(score>best) {best=score;left=p;}
                    return;
                }
                const Gate &helper=p.part[0];
                Key key{helper.c,helper.args};
                auto found=terms.find(key);
                if(found==terms.end()) {
                    if(terms.size()<32768) terms.emplace(key,p);
                    return;
                }
                const Plan &old=found->second;
                if(!free(old)) {found->second=p;return;}
                if(old.w.contains(v) || old.w.contains(p.w.mid[0])) return;
                double benefit=p.gain+old.gain+l.cells[helper.c].area/l.areaUnit;
                if(benefit<=0) return;
                double score=benefit+penalty*(min(p.speed,0.)+min(old.speed,0.));
                if(score>best) {best=score;left=old;right=p;}
            });
            if(!left.w.root) continue;
            reserve(left);
            if(right.w.root) reserve(right);
            edits.emplace_back(left,right);
        }
        if(!edits.empty()) apply(edits);
        arr=nullptr;
        return int(edits.size());
    }
};
