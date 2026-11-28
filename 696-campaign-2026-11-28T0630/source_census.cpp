// Reuse the independently checked #696 engine, without modifying the earlier campaign.
#define main previous_campaign_main
#include "../696-campaign-2026-11-28T0426/steady_trip.cpp"
#undef main

struct Block {
    std::vector<int> holes;
    int lo() const { return holes.front(); }
    int hi() const { return holes.back(); }
};

std::vector<Block> groupsThrough(const Tape& tape, int end) {
    std::vector<Block> groups;
    int begin = origin-tape.head+1;
    if (!tape.read(origin-begin)) ++begin; // forced leading blip
    for (int p=firstHole(tape,begin,end);p<=end;p=firstHole(tape,p+1,end)) {
        if (groups.empty() || residue(groups.back().hi())!=residue(p)) groups.push_back({});
        groups.back().holes.push_back(p);
    }
    return groups;
}

std::string compactWord(const Block& b) {
    const int size = (b.hi()-b.lo())/3+1;
    if (size>128) return "-";
    std::string digits((size+3)/4,'0');
    const std::string hex = "0123456789abcdef";
    for (int p:b.holes) {
        const int e=(b.hi()-p)/3;
        auto& c=digits[digits.size()-1-e/4];
        c=hex[hex.find(c) | (1 << (e%4))];
    }
    return digits;
}

void printBlock(const Block& b, const char* kind, int n, std::uint64_t steps, int index, int cut) {
    std::cout << kind << '\t' << n << '\t' << steps << '\t' << index << '\t' << cut << '\t'
              << b.lo() << '\t' << b.hi() << '\t' << b.holes.size() << '\t'
              << compactWord(b) << '\n';
}

struct WaitingAudit {
    std::uint64_t ordinaryFolds = 0, packedBulk = 0, risk = 0, singletons = 0, typeTwo = 0;
    std::unordered_map<int,std::uint64_t> gapCounts;
    int q = 0, afterSingleton = 0;
    bool observed=false, singleton=false;

    void before(const Tape& tape, int cut) {
        observed=false;
        singleton=false;
        const int last=std::max(1,(origin-cut+1)/64);
        const int highest=tape.head/64;
        for (int w=highest;w>=last;--w) {
            const Word zeros=~tape.data[w], next=~tape.data[w-1];
            const Word near=(zeros<<1)|(next>>63), distance2=(zeros<<2)|(next>>62);
            const Word token=zeros&~near&distance2;
            const Word all=(zeros&near)|token;
            const Word selected=w==highest ? all&through(tape.head%64) : all;
            if (!selected) continue;
            const int k=63-std::countl_zero(selected);
            if ((token>>k)&1) return;
            const int p=origin-(64*w+k);
            if (p+1>=cut) return;
            const int head=origin-tape.head;
            if (p<=head) return; // forced leading blip
            q=p+1;
            observed=true;
            ++ordinaryFolds;
            int left=p;
            while (left-3>head && !tape.read(origin-(left-3))) left-=3;
            const int previous=lastHole(tape,head+1,left-1);
            if (previous>head && residue(previous)!=residue(left)) {
                const int gap=left-previous;
                ++packedBulk;
                ++gapCounts[gap];
                if (gap==4) ++risk;
            }
            const int nextHole=firstHole(tape,q+1,origin-tape.record+6);
            if (residue(nextHole)!=residue(q)) {
                ++singletons;
                singleton=true;
                afterSingleton=nextHole;
            }
            return;
        }
    }

    void after(const Tape& tape, const Trip& event) {
        if (!observed) return;
        require(origin-event.farthest==q && !event.firstF,"independent waiting-turn scan disagrees");
        if (!singleton) return;
        int low=origin-tape.head+1;
        if (!tape.read(origin-low)) ++low;
        const int left=lastHole(tape,low,q-2);
        if (left>=low && (afterSingleton-left)%3==2) ++typeTwo;
    }

    void print(const char* path) const {
        std::ofstream out(path);
        require(out.good(),"could not open waiting audit");
        out << "Ordinary non-blip folds before the current outer cut: " << ordinaryFolds
            << "\nPacked bulk inputs ending in those folds: " << packedBulk
            << "\nPacked with preceding gap 4: " << risk
            << "\nSingleton right sides touched: " << singletons
            << "\nAfter a singleton deletion, a surviving gap of type 2: " << typeTwo << '\n';
        std::vector<std::pair<int,std::uint64_t>> sorted(gapCounts.begin(),gapCounts.end());
        std::sort(sorted.begin(),sorted.end());
        for (const auto& [gap,count]:sorted) out << gap << '\t' << count << '\n';
    }
};

int main(int argc, char** argv) try {
    require(argc==2 || argc==3,"usage: source_census band.tsv [waiting-summary.txt]");
    const Band band(argv[1]);
    constexpr int limit=2815420;
    Tape tape(limit);
    const auto start=std::chrono::steady_clock::now();
    int index=-1, births=0, companions=0, deepTokens=0;
    WaitingAudit waiting;
    std::uint64_t steps=0;
    std::cout << "kind\tcompleted\tsteps\trow\tcut\tlo\thi\tweight\tword_hex\n";
    for (int n=0;n<limit;++n) {
        require(std::chrono::steady_clock::now()-start<std::chrono::seconds(180),"census exceeded budget");
        if (n==4059) {
            require(steps==9224817,"incorrect rank seed steps");
            index=band.index(tape);
            require(index==0,"incorrect rank seed row");
        }
        const int oldRecord=tape.record;
        const int c=origin-oldRecord-216;
        const bool audit=argc==3 && n>=1776592;
        if (audit) waiting.before(tape,c);
        const auto event=macro(tape);
        if (audit) waiting.after(tape,event);
        require(!event.halted,"F0 before census limit");
        steps+=event.steps;
        if (index<0) continue;
        if (event.firstF && origin-event.firstF<c) ++deepTokens;
        if (event.farthest>oldRecord+217) continue;
        const int after=band.index(tape);
        if (after==index) continue;
        require(after==band.rows[index].primary || after==band.rows[index].fringe,"unadmitted band move");
        if (n+1==1776592) {
            require(index==1033 && after==1034 && steps==1658474837286,"wrong guarded anchor");
            const int nextCut=origin-tape.record-216;
            const auto groups=groupsThrough(tape,origin-tape.record+4);
            for (const auto& b:groups) {
                if (b.hi()<nextCut) printBlock(b,"stock",n+1,steps,after,nextCut);
                else if (b.lo()<nextCut) printBlock(b,"straddles",n+1,steps,after,nextCut);
            }
        }
        if (n+1>1776592 && (index==1025 || index==1030)) {
            const int target=index==1025 ? c-2 : c+35;
            const auto groups=groupsThrough(tape,origin-tape.record+4);
            const auto found=std::find_if(groups.begin(),groups.end(),[&](const Block& b){return b.hi()==target;});
            require(found!=groups.end(),"prescribed lineage endpoint missing");
            if (index==1025) {
                ++births;
                printBlock(*found,"export",n+1,steps,after,c);
            } else {
                ++companions;
                printBlock(*found,"companion",n+1,steps,after,c);
            }
        }
        index=after;
    }
    require(steps==4161556628850 && births==2 && companions==2 && deepTokens==0,"unexpected final census");
    if (argc==3) waiting.print(argv[2]);
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
