// SPDX-License-Identifier: Apache-2.0
// Fixed-period area recovery for the dual-phase mapper. Included in techmap.cpp.
// One call updates one cover. The outer search owns sign-off on that candidate
// with the original per-corner timing tables.
#pragma once

class AreaRecovery {
    Mapper &mapper;
    Design &d;
    const Library &l;
    const Sdc &s;

    // Cache a small load/slew grid for each input pin. Collapse all edge senses
    // and corners before the search. This is a screening model: interpolation
    // of an envelope need not reproduce any particular corner's actual path.
    static constexpr int N = 4;
    struct ArcSummary {
        double slow = 0, fast = inf, slew = 0;
    };
    struct Axis {
        double x[N]{};
        void set(double span) {
            x[1] = span / 16;
            x[2] = span / 4;
            x[3] = span;
        }
        int bracket(double v, double &a) const {
            int i = (v <= x[1] ? 0 : v <= x[2] ? 1 : 2);
            a = (v - x[i]) / (x[i+1] - x[i]);
            return i;
        }
    };
    struct Model {
        Axis transition, load;
        double cap[W]{}, maxLoad = inf, maxSlew = inf, maxFan = inf;
        vector<array<ArcSummary,N*N>> grid;
        vector<pair<int,int>> swaps;
        static double mix(double a, double b, double t) { return a + t * (b - a); }
        static bool symmetric(const Cell &c, int i, int j) {
            for (int k = 0; k < (1 << c.n); ++k) {
                int b = ((k >> i) ^ (k >> j)) & 1;
                int p = k ^ (b << i) ^ (b << j);
                if (((c.truth >> k) ^ (c.truth >> p)) & 1) return false;
            }
            return true;
        }
        void build(const Cell &c, const Library &lib) {
            grid.resize(c.n);
            double x = 0, y = 0;
            for (const View &v : c.view) {
                for (int p = 0; p < c.n; ++p) cap[p] = max(cap[p],v.cap[p]);
                maxLoad = min(maxLoad,v.maxCap);
                maxFan = min(maxFan,v.maxFan);
                maxSlew = min(maxSlew,v.maxSlew);
                for (const Arc &arc : v.arcs) {
                    for (int e : {0,1}) {
                        x = max({x,arc.delay[e].x.back(),arc.slew[e].x.back()});
                        y = max({y,arc.delay[e].y.back(),arc.slew[e].y.back()});
                    }
                }
            }
            transition.set(x > 0 ? x : lib.timeUnit);
            load.set(y > 0 ? y : lib.capUnit);
            int ignored = 0;
            for (const View &v : c.view) for (const Arc &a : v.arcs)
                for (int e : {0,1}) for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) {
                    auto &m = grid[a.pin][i*N+j];
                    double t = a.delay[e].at(transition.x[i],load.x[j],ignored);
                    m.slow = max(m.slow,t);
                    m.fast = min(m.fast,t);
                    m.slew = max(m.slew,a.slew[e].at(transition.x[i],load.x[j],ignored));
                }
            for (int i = 0; i < c.n; ++i)
                for (int j = 0; j < i; ++j)
                    if (symmetric(c,i,j)) swaps.emplace_back(i,j);
        }
        ArcSummary at(int pin, double input, double output) const {
            double u, v;
            int row = transition.bracket(input,u);
            int k = row * N + load.bracket(output,v);
            const ArcSummary *p = &grid[pin][k];
            auto sample = [&](double ArcSummary::*field) {
                double a = mix(p[0].*field,p[1].*field,v);
                double b = mix(p[N].*field,p[N+1].*field,v);
                return max(0.,mix(a,b,u));
            };
            double hi = sample(&ArcSummary::slow);
            double lo = sample(&ArcSummary::fast);
            return {max(hi,lo),min(hi,lo),sample(&ArcSummary::slew)};
        }
    };

    struct Arrival {
        double late = -inf, early = inf, slew = 0;
    };
    struct Net {
        Arrival arrival;
        double load = 0, latest = inf, earliest = -inf;
        int fan = 0, rank = 0;
        bool packed = false, touched = false;
    };
    vector<Model> model;
    vector<Net> nets;
    struct Saved { int v; Net net; };
    vector<Saved> changed;
    double gain = 0;
    bool structural = false;

    Arrival estimate(const Gate &g, double load) const {
        Arrival out;
        const Model &m = model[g.c];
        for (int p = 0; p < l.cells[g.c].n; ++p) {
            int w = g.args[p];
            const Arrival &in = nets[w].arrival;
            if (in.late <= -inf) continue;
            auto arc = m.at(p,in.slew,load);
            out.late = max(out.late,in.late + arc.slow);
            out.early = min(out.early,in.early + arc.fast);
            out.slew = max(out.slew,arc.slew);
        }
        return out;
    }

    // Each endpoint constrains setup and hold independently. At a reconvergent
    // net, intersect the windows of all fanouts, including opposite polarities.
    void constrain(int v) {
        const auto &g = d.net[v];
        const auto &z = nets[v];
        for (int p = 0; p < l.cells[g.c].n; ++p) {
            Net &input = nets[g.args[p]];
            auto arc = model[g.c].at(p,input.arrival.slew,z.load);
            input.latest = min(input.latest,z.latest - arc.slow);
            input.earliest = max(input.earliest,z.earliest - arc.fast);
        }
    }

    void initialize(double period) {
        nets.assign(d.net.size(),Net{});
        for (int i = 0; i < d.ni; ++i) {
            auto &in = nets[2*i+2];
            in.arrival = {s.inHi[i],s.inLo[i],s.inSlew[i]};
            in.rank = 1;
        }
        for (int i = 0; i < d.no; ++i) {
            Net &out = nets[d.ports[i]];
            out.load += s.outLoad[i];
            ++out.fan;
            out.latest = min(out.latest,period - s.setup - s.outHi[i]);
            out.earliest = max(out.earliest,s.hold - s.outLo[i]);
        }
        int rank = 1;
        structural = !mapper.imported;
        for (int v : d.order) {
            const Gate &g = d.net[v];
            nets[v].rank = ++rank;
            // A hold branch is a proved, electrically checked unit. Keep its
            // original sizing and account for its input load.
            if (v>=2*d.n) nets[v].packed=true;
            if (g.owner) {
                nets[g.owner].packed = nets[v].packed = true;
                continue;
            }
            // A packed instance presents its input load exactly once.
            for (int p = 0; p < l.cells[g.c].n; ++p) {
                Net &z = nets[g.args[p]];
                ++z.fan;
                z.load += model[g.c].cap[p];
            }
        }
        for (int v : d.order)
            nets[v].arrival = estimate(d.net[v],nets[v].load);
        for (auto it = d.order.rbegin(); it != d.order.rend(); ++it)
            constrain(*it);
    }

    bool admissible(int v, const Gate &g, Arrival &next) const {
        const auto &z = nets[v];
        const auto &m = model[g.c];
        if (z.load > min(s.maxCap,m.maxLoad) || z.fan > min(s.maxFan,m.maxFan)) return false;
        next = estimate(g,z.load);
        // Keep existing violations from growing. A target tighter than the
        // current cover can still recover area on unrelated noncritical cones.
        return next.slew <= min(s.maxSlew,m.maxSlew) &&
               next.late <= max(z.latest,z.arrival.late) &&
               next.early >= min(z.earliest,z.arrival.early);
    }

    Net &touch(int v) {
        Net &z = nets[v];
        if (!z.touched) {
            changed.push_back({v,z});
            z.touched = true;
        }
        return z;
    }

    // The prospective inputs are referenced first, so a leaf retained by the
    // new cover is never charged as a deleted node. Bound the rollback log by
    // rejecting an expensive proposal, never by estimating its remaining area.
    bool release(const Gate &g) {
        for (int i = 0; i < l.cells[g.c].n; ++i) {
            int v = g.args[i];
            Net &z = touch(v);
            z.load = max(0.,z.load - model[g.c].cap[i]);
            if (--z.fan > 0 || z.rank <= 1) continue;
            if (z.packed || changed.size() > 128) return false;
            gain += l.cells[d.net[v].c].area;
            if (!release(d.net[v])) return false;
        }
        return true;
    }

    bool propose(int v, const Gate &g, double threshold, Arrival &candidate) {
        const auto &from = d.net[v];
        gain = l.cells[from.c].area - l.cells[g.c].area;
        for (int p = 0; p < l.cells[g.c].n; ++p) {
            Net &z = touch(g.args[p]);
            ++z.fan;
            z.load += model[g.c].cap[p];
        }
        if (!release(from) || gain < threshold) return false;
        // Re-estimate only affected drivers, with the new fanout and pin
        // capacitance. An unrelated branch sharing a driver also limits it.
        sort(changed.begin(),changed.end(),[](const Saved &a,const Saved &b) {
            return a.net.rank < b.net.rank;
        });
        for (const auto &x : changed) {
            Net &z = nets[x.v];
            if (z.fan == 0 || z.rank <= 1 || (z.load == x.net.load && z.fan == x.net.fan)) continue;
            Arrival next;
            if (!admissible(x.v,d.net[x.v],next)) return false;
            z.arrival = next;
        }
        return admissible(v,g,candidate);
    }

    void finish(bool commit) {
        for (const auto &x : changed) {
            if (commit) nets[x.v].touched = false;
            else nets[x.v] = x.net;
        }
        changed.clear();
    }

    bool available(int wire, int root) const {
        const auto &w = nets[wire];
        return !d.net[wire].aux && w.rank > 0 && w.rank < nets[root].rank &&
               (w.rank == 1 || w.fan > 0);
    }

    bool improve(int v, int effort) {
        const auto &z = nets[v];
        if (!z.fan || z.packed) return false;
        Gate &original = d.net[v];
        const Cell &old = l.cells[original.c];
        double best = 1e-12 * l.areaUnit;
        double bestDelay = inf;
        Gate winner;
        auto consider = [&](const Gate &trial) {
            Arrival result;
            bool feasible = propose(v,trial,best,result);
            if (feasible && (gain > best || result.late < bestDelay)) {
                winner = trial;
                best = gain;
                bestDelay = result.late;
            }
            finish(false);
            return feasible;
        };

        // Exact same truth table, including input order. Move a late or
        // heavily loaded driver to a better pin only inside a proven symmetry.
        for (int id : l.sizes[old.group]) {
            if (old.area - l.cells[id].area < best) break;
            Gate trial = original;
            trial.c = id;
            if (consider(trial)) break;
            if (effort > 1) {
                bool feasible = false;
                for (auto [i,j] : model[id].swaps) {
                    if (trial.args[i] == trial.args[j]) continue;
                    swap(trial.args[i],trial.args[j]);
                    feasible = consider(trial);
                    swap(trial.args[i],trial.args[j]);
                    if (feasible) break;
                }
                if (feasible) break;
            }
        }

        // Reuse a separately demanded opposite phase if it precedes this
        // one. Tying every pin also supports libraries without a unary INV.
        if (structural && !original.aux && available(v^1,v) && original.args[0] != (v^1)) {
            Pins pins{};
            pins.fill(v^1);
            for (int id : l.sizes[l.cells[l.inv].group])
                if (consider(Gate{id,pins})) break;
        }

        // Only use already available literals. Unused d.net slots may still
        // contain gates from an earlier round and must never be reactivated.
        if (structural && !original.aux && effort > 1 && v/2 > d.ni) {
            const auto &cuts = mapper.cuts[v/2];
            int budget = effort == 2 ? 8 : 20;
            for (int k = 1; k < cuts.size && budget; ++k) {
                const auto &cut = cuts.a[k];
                Word truth = cut.truth ^ ((v&1) ? mask(cut.n) : 0);
                const auto &lookup = l.functions[cut.n];
                auto found = lookup.find(truth);
                if (found == lookup.end()) continue;
                for (const auto &match : found->second) {
                    Pins args{};
                    bool valid = true;
                    for (int j = 0; j < cut.n; ++j) {
                        int p = match.perm[j];
                        args[j] = 2*cut.leaf[p] + ((match.phase >> p)&1);
                        if (!available(args[j],v)) { valid = false; break; }
                    }
                    if (!valid || (old.group == l.cells[match.c].group && args == original.args))
                        continue;
                    // The size groups are in nondecreasing area order. For
                    // one support the cone saving is independent of drive.
                    for (int id : l.sizes[l.cells[match.c].group]) {
                        --budget;
                        if (consider(Gate{id,args}) || !budget || gain < best) break;
                    }
                    if (!budget) break;
                }
            }
        }
        if (winner.c < 0) return false;
        Arrival next;
        bool commit = propose(v,winner,best,next);
        finish(commit);
        if (commit) {
            original = winner;
            nets[v].arrival = next;
        }
        return commit;
    }

public:
    explicit AreaRecovery(Mapper &m) : mapper(m), d(m.d), l(m.l), s(m.s) {}

    // period is the absolute clock period in ns. Input and output delays and
    // clock uncertainty are included once, at their respective endpoints.
    int run(double period, int effort = 1) {
        if (effort <= 0 || d.order.empty()) return 0;
        need(isfinite(period) && period > 0, "invalid area recovery period");
        if (model.empty()) {
            model.resize(l.cells.size());
            for (size_t i = 0; i < l.cells.size(); ++i) model[i].build(l.cells[i],l);
            changed.reserve(128);
        }
        initialize(period);
        int accepted = 0;
        for (auto it = d.order.rbegin(); it != d.order.rend(); ++it) {
            int v = *it;
            if (!nets[v].fan) continue;
            accepted += improve(v,effort);
            // Earlier fanins see any tighter window imposed by the new cover.
            // Existing constraints are retained as conservative guards.
            constrain(v);
        }
        if (accepted) {
            d.order.erase(remove_if(d.order.begin(),d.order.end(),
                [&](int a){ return !nets[a].fan && !nets[a].packed; }),d.order.end());
            for (int a = 2; a < 2*d.n; ++a) {
                mapper.live[a] = nets[a].fan;
                mapper.load[a] = nets[a].load;
            }
        }
        return accepted;
    }
};
