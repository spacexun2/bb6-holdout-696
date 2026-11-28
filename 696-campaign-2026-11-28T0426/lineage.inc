// Included after the tape and one-trip definitions. All coordinates here are physical.

int firstHole(const Tape& tape, int low, int high) {
    if (low > high) return high+1;
    const int first = origin-low, last = origin-high;
    for (int word=first/64;word>=last/64;--word) {
        Word mask = ~tape.data[word];
        if (word == first/64) mask &= through(first%64);
        if (word == last/64) mask &= allBits << (last%64);
        if (mask) return origin-(word*64+63-std::countl_zero(mask));
    }
    return high+1;
}

int lastHole(const Tape& tape, int low, int high) {
    if (low > high) return low-1;
    const int first = origin-low, last = origin-high;
    for (int word=last/64;word<=first/64;++word) {
        Word mask = ~tape.data[word];
        if (word == first/64) mask &= through(first%64);
        if (word == last/64) mask &= allBits << (last%64);
        if (mask) return origin-(word*64+std::countr_zero(mask));
    }
    return low-1;
}

int residue(int value) {
    return (value%3+3)%3;
}

struct Lane {
    int id;
    int low, high;
    int fullPasses = 0, leftCuts = 0, rightCuts = 0, markerClips = 0;
    int removedAt = -1;
};

struct Lineage {
    std::vector<Lane> lanes;
    std::ofstream out;
    Lineage() = default;
    explicit Lineage(const char* path) : out(path) {
        require(out.good(),"could not open lineage output");
        out << "status\tcompleted_trips\tsteps\tid\tleft\tright\tfull_passes\tleft_cuts\t"
               "right_cuts\tmarker_clips\tremoved_at\n";
    }
    void record(const char* status, int trip, std::uint64_t steps, const Lane& a) {
        out << status << '\t' << trip << '\t' << steps << '\t' << a.id << '\t' << a.low
            << '\t' << a.high << '\t' << a.fullPasses << '\t' << a.leftCuts << '\t'
            << a.rightCuts << '\t' << a.markerClips << '\t' << a.removedAt << '\n';
    }
    void checkpoint(const char* status, int trip, std::uint64_t steps) {
        if (!out.is_open()) return;
        for (const auto& a: lanes) record(status,trip,steps,a);
    }
    void initialize(const Tape& tape, int trip, std::uint64_t steps) {
        if (!out.is_open()) return;
        require(trip == 3967 && steps == 8803587 && origin-tape.record == 139, "wrong lineage seed");
        const int low = origin-tape.head+1, high = origin-tape.record+6;
        const int cut = origin-tape.record-105;
        int p = firstHole(tape,low,high);
        while (p < cut) {
            int start = p;
            int next = firstHole(tape,p+1,high);
            while (next <= high && residue(next) == residue(start)) {
                p = next;
                next = firstHole(tape,p+1,high);
            }
            if (p < cut) lanes.push_back({static_cast<int>(lanes.size()), start, p});
            p = next;
        }
        require(lanes.size()==11, "wrong lineage seed block count");
        checkpoint("anchor",trip,steps);
        audit(tape);
    }
    void audit(const Tape& tape) const {
        if (!out.is_open() || lanes.empty()) return;
        int left = origin-tape.head+1, right = origin-tape.record+6;
        if (!tape.read(origin-left)) ++left; // omit the forced blip's transient marker
        int previous = left-1;
        for (const auto& a: lanes) {
            if (a.removedAt >= 0) continue;
            require(previous < a.low && a.low <= a.high && a.high <= right,
                    "lineage ordering check failed");
            previous = a.high;
            require(lastHole(tape,left,a.low-1) < left ||
                    residue(lastHole(tape,left,a.low-1)) != residue(a.low),
                    "lineage left endpoint no longer maximal");
            const int next = firstHole(tape,a.high+1,right);
            require(next > right || residue(next) != residue(a.high),
                    "lineage right endpoint no longer maximal");
            int p = a.low;
            while (p < a.high) {
                p = firstHole(tape,p+1,a.high);
                require(p <= a.high && residue(p) == residue(a.low),
                        "lineage word failed the full same-lane scan");
            }
            require(!tape.read(origin-a.low) && !tape.read(origin-a.high),
                    "lineage audit endpoint missing");
        }
    }
    void follow(const Tape& tape, int oldHead, const Trip& event, int trip, std::uint64_t steps) {
        if (!out.is_open() || lanes.empty()) return;
        const int turn = origin-event.farthest;
        const int firstF = event.firstF ? origin-event.firstF : 1<<29;
        oldHead = origin-oldHead;
        for (auto& a: lanes) {
            if (a.removedAt >= 0 || turn < a.low) continue;
            require(firstF > a.high+3, "unmodeled token may affect an old lineage");
            if (turn == a.low) {
                ++a.leftCuts;
                if (a.low == a.high) {
                    a.removedAt = trip;
                    record("removed_by_left_cut",trip,steps,a);
                    continue;
                }
                a.low = firstHole(tape,a.low+1,a.high);
                require(a.low <= a.high && residue(a.low)==residue(a.high), "invalid lineage left cut");
            } else {
                require(turn > a.high && a.low >= oldHead+3, "unmodeled turn inside an old lineage");
                const int candidate = a.low-3;
                const bool markerClip = candidate == oldHead;
                if (markerClip) ++a.markerClips;
                if (turn == a.high+1) {
                    ++a.rightCuts;
                    const int newHigh = lastHole(tape,candidate+markerClip,a.high-1);
                    if (newHigh < candidate+markerClip) {
                        require(markerClip,"a bulk right-cut block disappeared");
                        a.removedAt = trip;
                        record("removed_by_both_clips",trip,steps,a);
                        continue;
                    }
                    a.high = newHigh;
                } else {
                    ++a.fullPasses;
                }
                a.low = markerClip ? firstHole(tape,candidate+1,a.high) : candidate;
                require(a.low <= a.high && residue(a.low)==residue(a.high), "invalid new old-span endpoints");
            }
            require(!tape.read(origin-a.low) && !tape.read(origin-a.high), "predicted old-lane endpoint missing");
        }
    }
};
