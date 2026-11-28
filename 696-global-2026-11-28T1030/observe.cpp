// Reuse the already verified packed engine. All observation logic is separate.
#define main earlier_campaign_main
#include "../696-campaign-2026-11-28T0426/steady_trip.cpp"
#undef main
#include <array>

constexpr int seedTrip=1776592;
constexpr int sampleTrips=1<<21;

struct Fold {
    int q;
    bool ordinary;
};

Fold inspect(const Tape& tape) {
    const int top=tape.head/64;
    for (int w=top; w>0; --w) {
        const Word z=~tape.data[w], next=~tape.data[w-1];
        const Word one=(z<<1)|(next>>63), two=(z<<2)|(next>>62);
        const Word token=z & ~one & two;
        const Word enabled=w==top ? through(tape.head%64) : allBits;
        const Word candidates=((z&one)|token)&enabled;
        if (candidates) {
            const int k=63-std::countl_zero(candidates);
            return {origin-(64*w+k)+1,!((token>>k)&1)};
        }
    }
    throw std::runtime_error("empty turn scan");
}

struct LeftEdit {
    int age, r, s;
};

struct BlockTag {
    int lo, hi, id;
    int clock=-1, age=0;
    int rootSpan=0, rootMismatch=-1;
    std::vector<LeftEdit> left;
    int lastDefect=-1;
};

struct Cumulative {
    std::uint64_t total=0, eligible=0, packed=0, rising=0, falling=0;
    std::uint64_t ordinary=0, bulk=0, earliest=0, atFour=0;
    std::uint64_t predicted=0, noProtectedRoot=0;
    int largestPredicted=0;
};

int runRight(const Tape& tape,const BlockTag& block) {
    int n=1;
    while (block.hi-3*n>=block.lo && !tape.read(origin-(block.hi-3*n))) ++n;
    return n;
}

int smallDefect(const Tape& tape,const BlockTag& block) {
    int count=0;
    for (int p=block.lo;p<=block.hi;p+=3) count+=tape.read(origin-p);
    return count;
}

std::string stockWord(const Tape& tape,const BlockTag& tag) {
    std::string digits(((tag.hi-tag.lo)/3+4)/4,'0');
    constexpr const char* hex="0123456789abcdef";
    for (int i=0;i<static_cast<int>(digits.size());++i) {
        int n=0;
        for (int j=0;j<4;++j) {
            const int p=tag.hi-3*(4*i+j);
            if (p>=tag.lo && !tape.read(origin-p)) n|=1<<j;
        }
        digits[digits.size()-1-i]=hex[n];
    }
    return digits;
}

int firstRootDifference(const Tape& tape,const BlockTag& tag) {
    for (int i=0;i<tag.rootSpan;++i) {
        const bool hole=!tape.read(origin-(tag.hi-3*i));
        if (hole!=((i & tag.clock)==0)) return i;
    }
    return -1;
}

int firstTaggedHole(const Tape& tape) {
    const int p=origin-tape.head+1;
    return p+(!tape.read(origin-p));
}

void initialize(const Tape& tape,int cut,std::vector<BlockTag>& tags,const std::string& prefix) {
    std::ofstream stock(prefix+"-stock.tsv");
    require(stock.good(),"cannot write stock");
    stock << "tag\tleft\tright\tword_hex\n";
    const int end=origin-tape.record+8;
    int p=firstHole(tape,firstTaggedHole(tape),end);
    while (p<cut) {
        const int lo=p;
        int q=firstHole(tape,p+1,end);
        while (q<=end && residue(p)==residue(q)) {
            p=q;
            q=firstHole(tape,p+1,end);
        }
        tags.push_back({lo,p,static_cast<int>(tags.size()+1)});
        stock << tags.back().id << '\t' << lo << '\t' << p << '\t'
              << stockWord(tape,tags.back()) << '\n';
        p=q;
    }
    require(tags.size()==41 && tags.back().lo==44 && tags.back().hi==86,"wrong stock");
}

void audit(const Tape& tape,const std::vector<BlockTag>& tags) {
    const int low=firstTaggedHole(tape), high=origin-tape.record+8;
    int prev=low-1;
    for (const auto& tag:tags) {
        require(prev<tag.lo && tag.lo<=tag.hi && !tape.read(origin-tag.lo) &&
                !tape.read(origin-tag.hi),"bad audited tag endpoints");
        const int l=lastHole(tape,low,tag.lo-1), r=firstHole(tape,tag.hi+1,high);
        require(l<low || residue(l)!=residue(tag.lo),"left endpoint was not maximal");
        require(r>high || residue(r)!=residue(tag.hi),"right endpoint was not maximal");
        for (int p=tag.lo; p<tag.hi;) {
            p=firstHole(tape,p+1,tag.hi);
            require(p<=tag.hi && residue(p)==residue(tag.lo),"mixed lane in audit");
        }
        prev=tag.hi;
    }
}

void recordEvent(std::ostream& out,const Tape& tape,const BlockTag& tag,int trip,int row,
                 int cut,int gap,int span,int r,Cumulative& sum) {
    const int defect=span<=120 ? smallDefect(tape,tag) : -1;
    if (defect>=0 && tag.lastDefect>=0) {
        sum.rising+=tag.lastDefect<defect;
        sum.falling+=tag.lastDefect>defect;
    }
    if (gap!=4) return;
    ++sum.atFour;
    sum.packed+=(r==span);
    out << trip << '\t' << row << '\t' << cut << '\t' << tag.id << '\t' << tag.lo
        << '\t' << tag.hi << '\t' << span << '\t' << r << '\t' << defect
        << '\t' << tag.clock << '\t' << tag.age << '\t' << tag.rootSpan << '\t' << tag.rootMismatch << '\t';
    for (std::size_t j=0;j<tag.left.size();++j) {
        if (j) out << ',';
        const auto& e=tag.left[j];
        out << e.age << ':' << e.r << ':' << e.s;
    }
    if (span<=120) out << '\t' << stockWord(tape,tag);
    else out << "\t-";
    out << '\n';
}

int main(int argc,char** argv) try {
    require(argc==3,"usage: observe band.tsv output-prefix");
    const Band band(argv[1]);
    const std::string prefix=argv[2];
    std::ofstream binary(prefix+"-turns.bin",std::ios::binary), candidates(prefix+"-candidates.tsv");
    require(binary.good() && candidates.good(),"cannot open observation outputs");
    candidates << "trip\trow\tcut\ttag\tleft\tright\tspan\ttrailing\tdefect\tclock\tage\troot_span\troot_mismatch\tleft_edits\tword_hex\n";
    const int limit=seedTrip+sampleTrips;
    const auto time=std::chrono::steady_clock::now();
    Tape tape(limit);
    std::vector<BlockTag> tags;
    Cumulative sum;
    int row=-1, visible=0;
    std::uint64_t steps=0;
    for (int trip=0;trip<limit;++trip) {
        require(std::chrono::steady_clock::now()-time<std::chrono::seconds(240),"observation wall-clock cap");
        if (trip==4059) {
            require(steps==9224817,"wrong lower checkpoint");
            row=band.index(tape);
            require(row==0,"wrong lower row");
        }
        const int head=origin-tape.head, oldRecord=tape.record, cut=origin-oldRecord-216;
        const int priorRow=row;
        if (trip==seedTrip) {
            require(steps==1658474837286 && cut==53 && row==1034,"wrong guarded anchor");
            initialize(tape,cut,tags,prefix);
            audit(tape,tags);
        }
        Fold fold{0,false};
        int pair=-1, rr=0, ss=0;
        if (!tags.empty()) {
            fold=inspect(tape);
            if (fold.ordinary && fold.q>head+1) {
                ++sum.ordinary;
                for (int i=0;i+1<static_cast<int>(tags.size());++i) {
                    auto& tag=tags[i];
                    if (tag.hi!=fold.q-1 || tags[i+1].lo!=fold.q) continue;
                    pair=i;
                    rr=runRight(tape,tag);
                    const int next=firstHole(tape,fold.q+1,tags[i+1].hi);
                    require(next<=tags[i+1].hi && (next-fold.q)%3==0,"consumed tag or invalid left spacing");
                    ss=(next-fold.q)/3;
                    if (i==0) { ++sum.earliest; break; }
                    ++sum.bulk;
                    const int gap=tag.lo-tags[i-1].hi, span=(tag.hi-tag.lo)/3+1;
                    require(gap>=4 && gap%3==1,"unauthorized exterior wall at bulk contact");
                    if (tag.clock>=0) {
                        ++sum.eligible;
                        require(tag.age==tag.clock,"older right reset and next-wall clock disagree");
                        if (0<=tag.rootMismatch && tag.rootMismatch<tag.rootSpan-1) {
                            require(tag.rootMismatch==rr,"protected root gave wrong next retreat");
                            ++sum.predicted;
                            sum.largestPredicted=std::max(sum.largestPredicted,rr);
                        } else {
                            ++sum.noProtectedRoot;
                        }
                    }
                    if (fold.q<cut) recordEvent(candidates,tape,tag,trip,row,cut,gap,span,rr,sum);
                    tag.lastDefect=span<=120 ? smallDefect(tape,tag) : -1;
                    break;
                }
            }
        }
        const auto event=macro(tape);
        require(!event.halted,"F0 on observed replay");
        steps+=event.steps;
        if (row>=0 && event.farthest<=oldRecord+217) {
            row=band.index(tape);
            require(row==priorRow || row==band.rows[priorRow].primary || row==band.rows[priorRow].fringe,
                    "band move not admitted");
            if (!tags.empty() && row!=priorRow) {
                require(row==band.rows[priorRow].primary,"steady path left its canonical edge");
                ++visible;
            }
        }
        if (tags.empty()) continue;
        const int turn=origin-event.farthest;
        require(!fold.ordinary || (!event.firstF && fold.q==turn),"ordinary probe disagrees");
        const int type=event.firstF ? 2 : turn==head+1 ? 0 : 1;
        const std::array<std::int32_t,4> packed{turn,cut,head,type+4*(row!=priorRow)};
        binary.write(reinterpret_cast<const char*>(packed.data()),sizeof(packed));
        if (type==1 && turn<cut) ++sum.total;
        require(!event.firstF || origin-event.firstF>tags.back().hi+3,"token reached tagged lanes");
        for (std::size_t i=0;i<tags.size();++i) {
            auto& tag=tags[i];
            if (turn<tag.lo) continue;
            if (turn==tag.lo) {
                require(tag.lo<tag.hi,"left cut deletes a label");
                tag.lo=firstHole(tape,tag.lo+1,tag.hi);
                if (tag.clock>=0) {
                    require(pair==static_cast<int>(i)-1 && ss>0,"untracked left reset");
                    tag.left.push_back({tag.age,rr,ss});
                }
            } else {
                require(turn>tag.hi && tag.lo>=head+3,"unexpected interior event");
                const int lo=tag.lo-3;
                bool edge=lo==head;
                if (turn==tag.hi+1) {
                    tag.hi=lastHole(tape,lo+edge,tag.hi-1);
                    require(tag.hi>=lo+edge,"right cut deletes a label");
                    tag.clock=i>0 && pair==static_cast<int>(i) ? rr+ss : -1;
                    tag.age=0;
                    tag.left.clear();
                } else if (tag.clock>=0) {
                    ++tag.age;
                }
                tag.lo=edge ? firstHole(tape,lo+1,tag.hi) : lo;
                if (tag.age==0 && tag.clock>=0) {
                    tag.rootSpan=(tag.hi-tag.lo)/3+1;
                    tag.rootMismatch=firstRootDifference(tape,tag);
                }
            }
            require(tag.lo<=tag.hi && residue(tag.lo)==residue(tag.hi) &&
                    !tape.read(origin-tag.lo) && !tape.read(origin-tag.hi),"lost tag endpoint");
        }
        if (priorRow==1030 && row==1031) {
            const int nextCut=origin-tape.record-216;
            tags.push_back({nextCut-1,nextCut+35,static_cast<int>(tags.size()+1)});
        }
        if (trip%131072==0 || (row!=priorRow && row==1034)) audit(tape,tags);
    }
    audit(tape,tags);
    std::cout << "post-anchor trips " << sampleTrips << ", total trips " << limit << ", steps " << steps
              << ", visible source pulses " << visible << ", live tags " << tags.size() << '\n';
    std::cout << "ordinary non-blips " << sum.ordinary << ", outside " << sum.total
              << ", first-tag paired cuts " << sum.earliest << ", bulk tagged cuts " << sum.bulk << '\n';
    std::cout << "verified repeated bulk clocks " << sum.eligible << ", gap-four outside folds " << sum.atFour
              << ", packed " << sum.packed << ", sampled small-word defect rises " << sum.rising
              << ", falls " << sum.falling << '\n';
    std::cout << "next retreats predicted by protected root " << sum.predicted
              << ", unresolved by protected root " << sum.noProtectedRoot
              << ", largest predicted retreat " << sum.largestPredicted << '\n';
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
