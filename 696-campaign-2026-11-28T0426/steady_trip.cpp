// Standalone, word-parallel execution of the #696 table.
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr int origin = 1 << 20;
constexpr Word allBits = ~Word{0};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

Word through(int bit) {
    return allBits >> (63-bit);
}

struct Tape {
    std::vector<Word> data;
    int head = origin;
    int record = origin;
    explicit Tape(int tripLimit) : data((origin + tripLimit + 128)/64) {}
    bool read(int j) const { return (data[j/64] >> (j%64)) & 1; }
    void write(int j, bool bit) {
        const Word mask = Word{1} << (j%64);
        if (bit) data[j/64] |= mask;
        else data[j/64] &= ~mask;
    }
    std::string suffix(int length) const {
        std::string out;
        out.reserve(length);
        for (int j=record+length-1;j>=record;--j) out.push_back(read(j) ? '1' : '0');
        return out;
    }
};

struct Trip {
    std::uint64_t steps;
    int farthest;
    int firstF;
    bool halted;
    bool operator==(const Trip&) const = default;
};

Trip raw(Tape& tape) {
    struct Instruction { bool write; int delta; int next; };
    constexpr Instruction ins[][2] = {
        {{1,-1,1},{1,1,1}}, {{1,1,2},{0,-1,3}}, {{0,1,4},{1,1,0}},
        {{0,-1,5},{1,-1,0}}, {{1,1,4},{0,1,0}}, {{0,0,-1},{0,-1,1}}
    };
    const int stop = tape.head+1;
    std::uint64_t steps = 0;
    int head = tape.head, farthest = head, state = 0, firstF = 0;
    while (head != stop) {
        require(head > 4, "right coordinate exceeded fixed allocation");
        if (state == 5 && !firstF) firstF = head;
        const auto op = ins[state][tape.read(head)];
        if (op.next == -1) return {steps, farthest, firstF, true};
        tape.write(head,op.write);
        head += op.delta;
        farthest = std::min(farthest,head);
        state = op.next;
        ++steps;
    }
    require(state == 0 && !tape.read(stop), "return is not A on the fresh blank");
    tape.head = stop;
    tape.record = std::min(tape.record,farthest);
    return {steps,farthest,firstF,false};
}

Trip macro(Tape& tape) {
    const int highest = tape.head/64;
    for (int w=highest;w>0;--w) {
        const Word holes = ~tape.data[w];
        const Word next = ~tape.data[w-1];
        const Word right1 = (holes << 1) | (next >> 63);
        const Word right2 = (holes << 2) | (next >> 62);
        const Word turns = holes & right1;
        const Word tokens = holes & ~right1 & right2;
        const Word allowed = w == highest ? through(tape.head%64) : allBits;
        const Word candidates = (turns | tokens) & allowed;
        if (candidates == 0) continue;
        const int bit = 63-std::countl_zero(candidates);
        if ((tokens >> bit) & 1) return raw(tape);

        const int turn = 64*w+bit-1;
        const int lastHole = turn+1;
        const auto beforeTurn = [&](int wi) -> Word {
            if (wi < lastHole/64) return 0;
            const Word above = wi == lastHole/64 ? allBits << (lastHole%64) : allBits;
            return ~tape.data[wi] & above;
        };
        int holesCount = 0;
        for (int wi=highest;wi>=turn/64;--wi) {
            const Word current = beforeTurn(wi);
            const Word inward = beforeTurn(wi-1);
            Word rewrite = current ^ ((current << 3) | (inward >> 61));
            if (wi == lastHole/64) rewrite ^= Word{1} << (lastHole%64);
            const Word upper = wi == highest ? through(tape.head%64) : allBits;
            const Word lower = wi == turn/64 ? allBits << (turn%64) : allBits;
            const Word changed = upper & lower;
            holesCount += std::popcount(current & upper);
            tape.data[wi] = (tape.data[wi] & ~changed) | (~rewrite & changed);
        }
        const std::uint64_t length = tape.head-turn;
        const auto steps = 4*length-1-6*(holesCount-1);
        ++tape.head;
        tape.record = std::min(tape.record,turn);
        return {steps,turn,0,false};
    }
    throw std::runtime_error("turn scan exceeded fixed right allocation");
}

#include "lineage.inc"

struct Row { int phase, rank, primary, fringe; };

struct Band {
    std::vector<Row> rows;
    std::unordered_map<std::string,int> lookup;
    explicit Band(const char* path) {
        std::ifstream input(path);
        int index;
        Row row;
        std::string key;
        while (input >> index >> row.phase >> row.rank >> row.primary >> row.fringe >> key) {
            require(index == static_cast<int>(rows.size()) && key.size() == 217 &&
                    lookup.emplace(key,index).second, "invalid band row");
            rows.push_back(row);
        }
        require(rows.size() == 1036 && rows[0].rank == 955, "invalid band table");
    }
    int index(const Tape& tape) const {
        const auto key = tape.suffix(217);
        auto position = lookup.find(key);
        require(position != lookup.end(), "visited suffix is outside the certified graph");
        return position->second;
    }
};

void selfCheck() {
    // Mix short unaligned tapes, dense ordinary words, and all finite inputs up to 12 bits.
    Tape base(256);
    base.data.resize(origin/64+5);
    for (int edge : {0,1,2,3,61,62,63,64,65}) {
        base.head = origin+edge;
        base.record = base.head;
        for (int bits=0;bits<(1<<12);++bits) {
            for (int j=0;j<13;++j) base.write(base.head-j, j != 0 && ((bits>>(j-1))&1));
            Tape reference=base, fast=base;
            const auto expected=raw(reference);
            const auto actual=macro(fast);
            require(actual == expected && fast.head == reference.head &&
                    fast.record == reference.record && fast.data == reference.data, "self-check mismatch");
        }
        std::fill(base.data.begin(),base.data.end(),0);
    }
    std::cout << "36864 finite tape and alignment self-checks passed.\n";
}

int main(int argc, char** argv) try {
    if (argc == 2 && std::string(argv[1]) == "--self-check") { selfCheck(); return 0; }
    if (argc < 2 || argc > 7) {
        std::cerr << "usage: steady_trip band.tsv [trip-limit [seconds-limit [post-steady-active-visits [schedule.tsv [lineage.tsv]]]]]\n";
        return 2;
    }
    const int tripLimit = argc >= 3 ? std::stoi(argv[2]) : 6000000;
    const int secondsLimit = argc >= 4 ? std::stoi(argv[3]) : 1600;
    const int extraActive = argc >= 5 ? std::stoi(argv[4]) : 0;
    require(0 < tripLimit && tripLimit <= 50000000 && 0 < secondsLimit && secondsLimit < 1800
            && extraActive >= 0, "invalid or excessive budget");
    const Band band(argv[1]);
    Tape tape(tripLimit);
    std::ofstream schedule;
    if (argc >= 6) {
        schedule.open(argv[5]);
        require(schedule.good(),"could not open schedule file");
        schedule << "trip\tsteps\tfrom_row\tto_row\tright_before\toutward_turn_depth\tactive_after_guard\n";
    }
    Lineage lineage = argc == 7 ? Lineage(argv[6]) : Lineage();
    const auto start = std::chrono::steady_clock::now();
    std::uint64_t steps = 0;
    int index = -1, projectedMoves = 0, activeVisits = 0, rawChecks = 0, tokenTrips = 0;
    int entered = -1, phase18 = -1, activeAfter18 = 0;
    int n = 0;
    for (;n<=tripLimit;++n) {
        if (n == 3967) lineage.initialize(tape,n,steps);
        if (n == 4059) {
            require(steps == 9224817 && tape.head == origin+4059, "blank seed mismatch");
            index = band.index(tape);
            require(index == 0,"certified seed row mismatch");
            std::cout << "seed trips=" << n << " steps=" << steps << " right=" << origin-tape.record << '\n' << std::flush;
        }
        if (n == tripLimit || std::chrono::steady_clock::now()-start >= std::chrono::seconds(secondsLimit)) break;
        const int oldHigh = tape.record;
        const int oldHead = tape.head;
        const bool audit = n<250 || n%8192 == 0 || n==4058 || n==25595;
        Trip event{};
        if (audit) {
            Tape reference=tape;
            const auto expected=raw(reference);
            event=macro(tape);
            require(event == expected && tape.data == reference.data && tape.head == reference.head &&
                    tape.record == reference.record, "macro/raw audit mismatch");
            ++rawChecks;
        } else {
            event=macro(tape);
        }
        steps += event.steps;
        if (event.firstF) ++tokenTrips;
        if (event.halted) {
            std::cout << "F0 trips=" << n << " steps=" << steps << " head=" << origin-event.farthest << '\n';
            return 3;
        }
        lineage.follow(tape,oldHead,event,n+1,steps);
        if (audit) lineage.audit(tape);
        if (index >= 0) {
            if (event.firstF) require(event.firstF <= oldHigh+212, "token reached a deep exterior position");
            if (event.farthest <= oldHigh+217) {
                const int updated=band.index(tape);
                if (updated != index) {
                    const auto old=band.rows[index], now=band.rows[updated];
                    require(updated == old.primary || updated == old.fringe, "unadmitted graph edge");
                    require((old.rank == 0 && now.rank == 0) || now.rank < old.rank, "bad rank");
                    ++projectedMoves;
                    if (old.phase != now.phase) {
                        ++activeVisits;
                        if (phase18 >= 0) ++activeAfter18;
                    }
                    if (phase18 >= 0 && schedule.is_open()) {
                        schedule << n+1 << '\t' << steps << '\t' << index << '\t' << updated << '\t'
                                 << origin-oldHigh << "\t-1\t" << activeAfter18 << '\n';
                    }
                    if (now.rank == 0 && entered < 0) {
                        entered=n+1;
                        lineage.audit(tape);
                        lineage.checkpoint("rank_zero",entered,steps);
                        std::cout << "rank_zero trips=" << entered << " steps=" << steps
                                  << " left=" << origin-tape.head << " right=" << origin-tape.record
                                  << " row=" << updated << " phase=" << now.phase
                                  << " moves=" << projectedMoves << " active=" << activeVisits
                                  << '\n' << std::flush;
                        if (extraActive == 0) { index=updated; ++n; break; }
                    }
                    if (old.rank == 0 && index == 1033 && phase18 < 0) {
                        require(updated == 1034 && tape.read(tape.record+217), "physical fringe guard seed mismatch");
                        phase18=n+1;
                        lineage.audit(tape);
                        lineage.checkpoint("guarded_source",phase18,steps);
                        if (schedule.is_open())
                            schedule << n+1 << '\t' << steps << '\t' << index << '\t' << updated << '\t'
                                     << origin-oldHigh << "\t-1\t0\n";
                        std::cout << "guarded_source trips=" << phase18 << " steps=" << steps << " row="
                                  << updated << " phase=" << now.phase << '\n' << std::flush;
                    } else if (phase18 >= 0) {
                        require(updated == old.primary, "non-canonical settled source transition");
                    }
                    index=updated;
                    if (phase18 >= 0 && activeAfter18 >= extraActive) { ++n; break; }
                }
            }
            if (phase18 >= 0 && schedule.is_open()) {
                const int depth = event.farthest-(oldHigh+217);
                if (0 <= depth && depth < 4096)
                    schedule << n+1 << '\t' << steps << '\t' << index << '\t' << index << '\t'
                             << origin-oldHigh << '\t' << depth << '\t' << activeAfter18 << '\n';
            }
        }
        if ((n+1)%50000 == 0) {
            std::cout << "checkpoint trips=" << n+1 << " steps=" << steps
                      << " moves=" << projectedMoves << " active=" << activeVisits
                      << " rank=" << (index<0 ? -1 : band.rows[index].rank) << '\n' << std::flush;
        }
    }
    lineage.audit(tape);
    lineage.checkpoint("end",n,steps);
    std::cout << "end trips=" << n << " steps=" << steps << " moves=" << projectedMoves
              << " active=" << activeVisits << " rank=" << (index<0 ? -1 : band.rows[index].rank)
              << " token_trips=" << tokenTrips << " independent_raw_audits=" << rawChecks
              << " post_guard_active=" << activeAfter18
              << " elapsed_s=" << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
    return entered < 0 || (extraActive > 0 && activeAfter18 < extraActive) ? 4 : 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
