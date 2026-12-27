// Search over complete covers and measured cone edits. Each step admits exactly
// one implementation to the independent NLDM evaluation and frontier.
struct SearchPoint {
    int step=-1, arm=-1;
    Metrics score;
    vector<int> order, path;
    vector<Gate> gates;
    vector<double> late;
    void capture(const Design &d, const Sta &sta, int index, int choice, const Metrics &m) {
        step=index; arm=choice; score=m;
        order=d.order;
        gates.clear();
        gates.reserve(order.size());
        for(int v:order) gates.push_back(d.net[v]);
        path=sta.hot;
        late=sta.arrival;
    }
    void restore(Design &d) const {
        d.order=order;
        for(size_t j=0;j<order.size();++j) d.net[order[j]]=gates[j];
    }
};

struct Portfolio {
    enum Strategy { COVER, CRITICAL, SHARE, RECOVER };
    struct Track {
        int calls=0;
        double merit=0;
    };
    array<Track,4> tracks{};
    // Preserve the four ordinary-cover anchors. One extra snapshot tracks
    // a bounded lineage of proved descendants, including auxiliary metadata.
    SearchPoint current, fast, feasible, small;
    SearchPoint child;
    int depth=0;
    Strategy previous=COVER;
    double scale,unit;
    bool compete;
    array<bool,4> enabled;
    Portfolio(const Library &l, const string &v):
      scale(l.timeUnit),unit(l.areaUnit),compete(v!="no_compete" && v!="no_both"),
      enabled{true,v!="no_critical" && v!="no_both",v!="no_sharing",v!="no_recovery"} {}

    static auto cost(const Metrics &m,int goal) {
        return make_tuple(m.drc,max(0.,-m.hold),goal==0 ? max(0.,-m.slack):0.,
                          goal==1 ? m.worst:m.area,goal==1 ? m.area:m.worst);
    }
    void remember(const Design &d,const Sta &sta,int index,int choice,const Metrics &m) {
        current.capture(d,sta,index,choice,m);
        if(fast.step<0 || cost(m,1)<cost(fast.score,1)) fast=current;
        if(small.step<0 || cost(m,2)<cost(small.score,2)) small=current;
        if(feasible.step<0 || cost(m,0)<cost(feasible.score,0)) feasible=current;
    }
    bool extend(Strategy op,bool imported) const {
        if(!compete || child.step<0 || previous==op || depth>=4) return false;
        return imported || tracks[op].calls%4!=3;
    }
    void rememberEdit(const Design &d,const Sta &sta,int index,int choice,
                      const Metrics &m,const Metrics &base,Strategy op,int generation) {
        // Restrict chaining to electrically safe progress. An unsuccessful
        // branch cannot replace a protected cover or poison the next edit.
        if(!compete || m.drc>base.drc || min(m.hold,0.)<min(base.hold,0.) ||
           min(m.slack,0.)<min(base.slack,0.)) return;
        if(op==RECOVER && m.area>=base.area) return;
        child.capture(d,sta,index,choice,m);
        depth=generation;
        previous=op;
    }
    Strategy refine(int step) const {
        if(!step) return COVER;
        constexpr Strategy order[]={RECOVER,CRITICAL,SHARE,RECOVER,SHARE,CRITICAL};
        for(int offset=0;offset<6;++offset) {
            auto op=order[(step-1+offset)%6];
            if(enabled[op]) return op;
        }
        return COVER;
    }
    Strategy propose(int step) const {
        // Keep the initial portfolio intact, including trained arm priors.
        if(step<8 || !(step&1)) return COVER;
        // A leave-one-out experiment gives an unused slot back to cover search.
        const Strategy slots[]={CRITICAL,RECOVER,SHARE,RECOVER,SHARE,CRITICAL,RECOVER,COVER};
        int j=(step-9)/2;
        Strategy op=slots[j%8];
        if(!enabled[op]) return COVER;
        if(!compete || j<8 || j%4!=3) return op;
        // Independent upper confidence estimate over rewrite families.
        double merit=-inf;
        for(int k=0;k<4;++k) if(enabled[k]) {
            const auto &t=tracks[k];
            double u=t.merit/(t.calls+1)+sqrt(0.75*log(step+1.)/(1+t.calls));
            if(u>merit) {merit=u;op=Strategy(k);}
        }
        return op;
    }
    const SearchPoint &parent(Strategy op) const {
        if(!compete) return current;
        int visit=tracks[op].calls;
        if(visit%4==3) return current;
        if(op==CRITICAL) return visit%3==0 ? fast : (visit%3==1 ? feasible:small);
        if(op==RECOVER) return visit%3==1 ? fast:feasible;
        return visit%3==2 ? small:feasible;
    }
    // Area improvements count within the same deadline. Delay improvements
    // count within an existing area limit. Include violations before awarding
    // a replacement, so an infeasible outlier cannot collect a win.
    double improvement(const Metrics &m,const Metrics &old) const {
        if(m.drc!=old.drc) return m.drc<old.drc ? 1.:-1.;
        if(min(0.,m.hold)!=min(0.,old.hold)) return m.hold>old.hold ? .75:-.75;
        if((m.slack>=0)!=(old.slack>=0)) return m.slack>=0 ? 1.:-1.;
        double dt=(old.worst-m.worst)/max(scale,abs(old.worst));
        double da=(old.area-m.area)/max(unit,old.area);
        double atDeadline=(m.slack>=min(0.,old.slack)) ? da:min(0.,dt);
        double atArea=m.area<=old.area ? dt:min(0.,da);
        return tanh(4*((m.slack>=0 ? 1.:0.35)*atDeadline+atArea+(m.slack<0 ? dt:0.)));
    }
    void update(Strategy op,double merit) {
        auto &t=tracks[op];++t.calls;t.merit+=merit;
    }
};
