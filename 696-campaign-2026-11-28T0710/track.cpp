// Use the established independent raw and word-parallel engines unchanged.
#define main preceding_campaign_main
#include "../696-campaign-2026-11-28T0426/steady_trip.cpp"
#undef main

struct Label {
    std::string id;
    int lo, hi;
    bool old;
    int born;
    std::uint64_t bornSteps;
    int passes=0, left=0, right=0, leading=0;
    int removed=0;
    int lastRightFull=-1, leftAfterRight=0, lastLeftFull=-1;
};

struct WordInfo {
    int weight=0, cyclic=0, leftBits=0, rightBits=0;
};

WordInfo wordInfo(const Tape& tape, int lo, int hi) {
    WordInfo out;
    for (int p=firstHole(tape,lo,hi);p<=hi;p=firstHole(tape,p+1,hi)) {
        require(residue(p)==residue(lo),"mixed residues in a tracked word");
        const int fromLeft=(p-lo)/3, fromRight=(hi-p)/3;
        ++out.weight;
        out.cyclic ^= 1 << (fromRight%9);
        if (fromLeft<9) out.leftBits |= 1 << fromLeft;
        if (fromRight<9) out.rightBits |= 1 << fromRight;
    }
    return out;
}

struct Observer {
    std::vector<Label> labels;
    std::ofstream oldTable, handoffs;
    int nextNew=1;
    int fullAuditAt=0;

    explicit Observer(const std::string& prefix)
      : oldTable(prefix+"-old.tsv"), handoffs(prefix+"-handoffs.tsv") {
        require(oldTable.good() && handoffs.good(),"cannot open observations");
        oldTable << "event\ttrip\tsteps\tid\tleft\tright\tweight\tpasses\tleft_cuts\tright_cuts\tmarker_clips\n";
        handoffs << "id\tevent\ttrip\tsteps\trow\tpulse\tcut\tlo\thi\tspan\tweight"
                 << "\tleft_gap\tright_gap\tleft_neighbor\tright_neighbor\tleft9\tright9\tcyclic9"
                 << "\tfull\tleft_cuts\tright_cuts\tprior_right_age\tlefts_since_right\tlast_left_age"
                 << "\tleft_neighbor_tail9\tright_neighbor_head9\n";
    }

    int lowHole(const Tape& tape) const {
        int p=origin-tape.head+1;
        if (!tape.read(origin-p)) ++p;
        return p;
    }

    void audit(const Tape& tape) const {
        const int low=lowHole(tape), high=origin-tape.record+12;
        std::vector<std::pair<int,int>> ranges;
        for (const auto& a:labels) {
            if (a.removed) continue;
            require(low<=a.lo && a.lo<=a.hi && a.hi<=high &&
                    !tape.read(origin-a.lo) && !tape.read(origin-a.hi),"wrong tracked endpoints");
            int prior=lastHole(tape,low,a.lo-1), next=firstHole(tape,a.hi+1,high);
            require(prior<low || residue(prior)!=residue(a.lo),"left merge or endpoint drift");
            require(next>high || residue(next)!=residue(a.hi),"right merge or endpoint drift");
            wordInfo(tape,a.lo,a.hi);
            ranges.emplace_back(a.lo,a.hi);
        }
        std::sort(ranges.begin(),ranges.end());
        for (std::size_t i=1;i<ranges.size();++i)
            require(ranges[i-1].second<ranges[i].first,"overlapping labels");
    }

    void oldRow(const char* event, const Tape& tape, int trip, std::uint64_t steps, const Label& a) {
        const int count=a.removed ? 0 : wordInfo(tape,a.lo,a.hi).weight;
        oldTable << event << '\t' << trip << '\t' << steps << '\t' << a.id << '\t' << a.lo << '\t'
                 << a.hi << '\t' << count << '\t' << a.passes << '\t' << a.left << '\t'
                 << a.right << '\t' << a.leading << '\n';
    }

    void oldCheckpoint(const char* event, const Tape& tape, int trip, std::uint64_t steps) {
        audit(tape);
        for (const auto& a:labels)
            if (a.old && !a.removed) oldRow(event,tape,trip,steps,a);
        oldTable.flush();
        handoffs.flush();
        fullAuditAt=trip;
    }

    void seed(const Tape& tape, int cut, int trip, std::uint64_t steps) {
        const int high=origin-tape.record+12;
        for (int p=firstHole(tape,lowHole(tape),high);p<=high;) {
            const int lo=p;
            int next=firstHole(tape,p+1,high);
            while (next<=high && residue(next)==residue(p)) {
                p=next;
                next=firstHole(tape,p+1,high);
            }
            if (lo>=cut) break;
            labels.push_back({"old-"+std::to_string(labels.size()+1),lo,p,true,trip,steps});
            p=next;
        }
        require(labels.size()==41 && labels.back().lo==44 && labels.back().hi==86,
                "old-stock census changed at anchor");
        oldCheckpoint("anchor",tape,trip,steps);
    }

    const Label* neighbor(int hole) const {
        for (const auto& a:labels)
            if (!a.removed && a.lo<=hole && hole<=a.hi) return &a;
        return nullptr;
    }

    std::string side(int hole, int limit, int outside, int cut) const {
        if (hole==outside) return "none";
        const Label* a=neighbor(hole);
        if (a) return a->id;
        return hole<cut && hole>=limit ? "unlabelled-exterior" : "band";
    }

    void observe(const char* event, const Tape& tape, int trip, std::uint64_t steps, int row, int pulse,
                 int cut, const Label& a, int rightAge, int lefts, int leftAge) {
        const int low=lowHole(tape), high=origin-tape.record+12;
        const int lp=lastHole(tape,low,a.lo-1), rp=firstHole(tape,a.hi+1,high);
        require(lp<low || residue(lp)!=residue(a.lo),"left merge in observed handoff");
        require(rp>high || residue(rp)!=residue(a.hi),"right merge in observed handoff");
        const auto word=wordInfo(tape,a.lo,a.hi);
        int leftNeighborBits=0, rightNeighborBits=0;
        for (int i=0;i<9 && lp-3*i>=low;++i)
            if (!tape.read(origin-(lp-3*i))) leftNeighborBits |= 1<<i;
        for (int i=0;i<9 && rp+3*i<=high;++i)
            if (!tape.read(origin-(rp+3*i))) rightNeighborBits |= 1<<i;
        handoffs << a.id << '\t' << event << '\t' << trip << '\t' << steps << '\t' << row << '\t'
                 << pulse << '\t' << cut << '\t' << a.lo << '\t' << a.hi << '\t'
                 << (a.hi-a.lo)/3+1 << '\t' << word.weight << '\t'
                 << (lp<low ? 0 : a.lo-lp) << '\t' << (rp>high ? 0 : rp-a.hi) << '\t'
                 << side(lp,low,low-1,cut) << '\t' << side(rp,low,high+1,cut) << '\t'
                 << word.leftBits << '\t' << word.rightBits << '\t' << word.cyclic << '\t'
                 << a.passes << '\t' << a.left << '\t' << a.right << '\t' << rightAge << '\t'
                 << lefts << '\t' << leftAge << '\t' << leftNeighborBits << '\t'
                 << rightNeighborBits << '\n';
    }

    void birth(const Tape& tape, int cut, int trip, std::uint64_t steps, int row, int pulse) {
        Label a{"new-"+std::to_string(nextNew++),cut-1,cut+35,false,trip,steps};
        const auto word=wordInfo(tape,a.lo,a.hi);
        require(word.weight==7 && word.rightBits==(0x11cb&511) &&
                !tape.read(origin-a.lo) && !tape.read(origin-a.hi),"incorrect companion birth");
        labels.push_back(a);
        observe("birth",tape,trip,steps,row,pulse,cut,labels.back(),-1,0,-1);
    }

    bool canFollow(const Trip& event) const {
        if (!event.firstF) return true;
        const int first=origin-event.firstF;
        return std::none_of(labels.begin(),labels.end(),[&](const Label& a) {
            return !a.removed && first<=a.hi+3; });
    }

    void follow(const Tape& tape, int oldHead, const Trip& event, int trip, std::uint64_t steps,
                int row, int pulse, int cut) {
        const int turn=origin-event.farthest;
        struct Note { std::size_t index; const char* reason; int rightAge, lefts, leftAge; };
        std::vector<Note> edited;
        for (std::size_t i=0;i<labels.size();++i) {
            auto& a=labels[i];
            if (a.removed || turn<a.lo) continue;
            if (turn==a.lo) {
                ++a.left;
                if (a.lastRightFull>=0) {
                    ++a.leftAfterRight;
                    a.lastLeftFull=a.passes;
                }
                if (a.lo==a.hi) {
                    a.removed=trip;
                    if (a.old) oldRow("deleted_at_left_cut",tape,trip,steps,a);
                    continue;
                }
                a.lo=firstHole(tape,a.lo+1,a.hi);
                if (!a.old) edited.push_back({i,"left",-1,0,-1});
            } else {
                if (!(turn>a.hi && a.lo>=oldHead+3)) {
                    throw std::runtime_error("turn inside a tracked block or an unsupported leading clip");
                }
                const int candidate=a.lo-3;
                const bool marker=candidate==oldHead;
                if (marker) ++a.leading;
                if (turn==a.hi+1) {
                    ++a.right;
                    const int previous=a.lastRightFull<0 ? -1 : a.passes-a.lastRightFull;
                    const int lastLeft=a.lastLeftFull<0 ? -1 : a.lastLeftFull-a.lastRightFull;
                    if (!a.old) edited.push_back({i,"right",previous,a.leftAfterRight,lastLeft});
                    a.lastRightFull=a.passes;
                    a.leftAfterRight=0;
                    a.lastLeftFull=-1;
                    const int newHigh=lastHole(tape,candidate+marker,a.hi-1);
                    if (newHigh<candidate+marker) {
                        require(marker,"a bulk right-cut block disappeared");
                        a.removed=trip;
                        if (a.old) oldRow("deleted_at_both_clips",tape,trip,steps,a);
                        continue;
                    }
                    a.hi=newHigh;
                } else {
                    ++a.passes;
                }
                a.lo=marker ? firstHole(tape,candidate+1,a.hi) : candidate;
            }
            require(a.lo<=a.hi && residue(a.lo)==residue(a.hi) &&
                    !tape.read(origin-a.lo) && !tape.read(origin-a.hi),
                    "tracked endpoints disagree with raw tape");
        }
        for (const auto& e:edited) {
            const auto& a=labels[e.index];
            if (!a.removed)
                observe(e.reason,tape,trip,steps,row,pulse,cut,a,e.rightAge,e.lefts,e.leftAge);
        }
    }
};

int main(int argc, char** argv) try {
    require(argc==5,"usage: track band.tsv output-prefix max-trips max-seconds");
    const Band band(argv[1]);
    const int limit=std::stoi(argv[3]), seconds=std::stoi(argv[4]);
    require(1776592<limit && limit<=18000000 && 0<seconds && seconds<=1740,"invalid replay budget");
    Tape tape(limit);
    Observer observer(argv[2]);
    int n=0, row=-1, pulse=0, guarded=0;
    std::uint64_t steps=0;
    std::string stop="trip cap";
    const auto start=std::chrono::steady_clock::now();
    for (;n<limit;++n) {
        if (std::chrono::steady_clock::now()-start>=std::chrono::seconds(seconds)) {
            stop="time cap"; break;
        }
        if (n==4059) {
            require(steps==9224817,"incorrect lower anchor");
            row=band.index(tape);
            require(row==0,"incorrect lower row");
        }
        const int oldHead=origin-tape.head, oldRecord=tape.record;
        const int from=row;
        const auto event=macro(tape);
        steps+=event.steps;
        if (event.halted || (guarded && !observer.canFollow(event))) {
            stop=event.halted ? "actual F0" : "token intersects tracked region";
            std::cout << "stop_attempt\t" << n+1 << '\t' << steps << '\t' << origin-event.firstF << '\n';
            break;
        }
        if (row>=0 && event.farthest<=oldRecord+217) {
            row=band.index(tape);
            require(row==from || row==band.rows[from].primary || row==band.rows[from].fringe,
                    "unexpected band successor");
        }
        const int cut=origin-tape.record-216;
        if (guarded) {
            if (row!=from) {
                require(row==band.rows[from].primary,"noncanonical source move");
                ++pulse;
            }
            observer.follow(tape,oldHead,event,n+1,steps,row,pulse,cut);
            if (from==1030 && row==1031) observer.birth(tape,cut,n+1,steps,row,pulse);
            if ((row!=from && row==1034) || n+1-observer.fullAuditAt>=500000) {
                observer.oldCheckpoint("checkpoint",tape,n+1,steps);
                std::cout << "checkpoint\t" << n+1 << '\t' << steps << '\t' << cut << '\t'
                          << pulse << '\t' << observer.nextNew-1 << std::endl;
            }
        }
        if (n+1==1776592) {
            require(row==1034 && cut==53 && steps==1658474837286,"wrong guarded anchor");
            observer.seed(tape,cut,n+1,steps);
            guarded=1;
        }
    }
    if (stop=="trip cap" || stop=="time cap")
        observer.oldCheckpoint("end",tape,n,steps);
    std::cout << "end\t" << n << '\t' << steps << '\t' << origin-tape.record-216 << '\t'
              << pulse << '\t' << observer.nextNew-1 << '\t' << stop << std::endl;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
