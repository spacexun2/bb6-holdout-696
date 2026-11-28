// Independent implementation of the published list semantics and the raw #58953 table.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::vector<std::uint8_t>;
using Clock = std::chrono::steady_clock;

void check(bool condition, const char* explanation) {
    if (!condition) throw std::runtime_error(explanation);
}

struct Turn {
    Word near;
    std::optional<Word> reservoir;
    Word frozen;
    bool prefix;
    bool tip;
    bool onLastOne;
};

struct Scan {
    Word zone;
    Word remaining;
    bool odd;
    bool stopped;
};

Scan rightward(Word input, bool addAtLeftEnd) {
    bool pending = false;
    std::size_t cursor = 0;
    if (addAtLeftEnd) input.insert(input.begin(),0);
    for (;cursor<input.size();++cursor) {
        if (pending && input[cursor]==0) break;
        pending = pending != (input[cursor]!=0);
        input[cursor] = pending;
    }
    Scan result{{},{},pending,cursor<input.size()};
    result.zone.assign(std::make_reverse_iterator(input.begin()+cursor),input.rend());
    if (result.stopped) result.remaining.assign(input.begin()+cursor+1,input.end());
    return result;
}

bool parity(const Word& bits) {
    bool out = false;
    for (auto bit:bits) out = out != (bit!=0);
    return out;
}

Word emitted(const Word& bits, bool start) {
    Word result(bits.size());
    for (std::size_t i=0;i<bits.size();++i) {
        start = start != (bits[i]!=0);
        result[bits.size()-1-i] = start;
    }
    return result;
}

struct Move {
    std::optional<Turn> result;
    const char* branch;
    const char* end;
    int absorbed;
};

Move advance(const Turn& source) {
    Word near = source.near;
    auto far = source.reservoir;
    bool prefix = source.prefix;
    const bool tip = !source.onLastOne && source.tip;
    const char* branch = "plain";
    int absorbed = 0;
    if (far) {
        const auto first = std::find(far->begin(),far->end(),1);
        absorbed = static_cast<int>(first-far->begin());
        near.insert(near.end(),absorbed,0);
        if (first==far->end()) {
            if (prefix) near.push_back(0);
            prefix = !prefix;
            far.reset();
            branch = "join";
        } else {
            far->erase(far->begin(),first);
            if (!parity(near)) {
                (*far)[0] = 0;
                branch = "odd";
            } else {
                prefix ^= parity(*far);
                auto swept = rightward(emitted(*far,false),true);
                if (swept.stopped || swept.odd) return {std::nullopt,"even","blocked_far",absorbed};
                far = std::move(swept.zone);
                branch = "even";
            }
        }
    }
    auto strip = emitted(near,true);
    if (!source.onLastOne) strip.push_back(1);
    strip.insert(strip.end(),source.frozen.begin(),source.frozen.end());
    if (!far) prefix ^= !parity(near);
    auto sweep = rightward(std::move(strip),!far);
    if (sweep.stopped)
        return {Turn{std::move(sweep.zone),std::move(far),std::move(sweep.remaining),prefix,tip,false},
                branch,"turn",absorbed};
    if (!sweep.odd && !tip) {
        if (far) return {std::nullopt,branch,"blank_inside",absorbed};
        return {Turn{{},std::move(sweep.zone),{},prefix,true,false},branch,"crossing_birth",absorbed};
    }
    if (sweep.odd && tip)
        return {Turn{std::move(sweep.zone),std::move(far),{},prefix,true,true},branch,"end_on_one",absorbed};
    sweep.zone.insert(sweep.zone.begin(),0);
    return {Turn{std::move(sweep.zone),std::move(far),{},prefix,true,false},branch,"end_rebuild",absorbed};
}

bool cleanFar(const Word& word) {
    const auto first = std::find(word.begin(),word.end(),1);
    if ((word.end()-first)%2) return false;
    for (auto p=first;p!=word.end();p+=2)
        if (*(p+1)) return false;
    return true;
}

int witnesses(const Word& word) {
    bool afterZero=false;
    bool odd=false;
    int found=0;
    for (auto bit:word) {
        if (bit) odd = !odd;
        else {
            if (afterZero && odd) ++found;
            afterZero=true;
            odd=false;
        }
    }
    return found+(afterZero && odd);
}

std::string bits(const Word& word, std::size_t width) {
    std::string out;
    for (std::size_t i=0;i<std::min(word.size(),width);++i) out.push_back('0'+word[i]);
    return out;
}

Word decode(const std::string& input) {
    Word out;
    for (char c:input) {
        check(c=='0' || c=='1',"expected a binary word");
        out.push_back(c=='1');
    }
    return out;
}

std::pair<Word,Word> tapeOf(const Turn& target) {
    Word left, right;
    auto encode=[](Word& cells,const Word& word) {
        for (auto bit:word) {
            cells.push_back(!bit);
            cells.push_back(1);
        }
    };
    encode(left,target.near);
    if (target.reservoir) {
        left.push_back(1);
        encode(left,*target.reservoir);
    }
    if (target.prefix) left.push_back(1);
    right.push_back(1);
    if (!target.onLastOne) {
        right.push_back(1);
        encode(right,target.frozen);
        if (target.tip) right.push_back(1);
    }
    return {std::move(left),std::move(right)};
}

struct Raw {
    struct Instruction { int write, shift, state; };
    static constexpr Instruction table[6][2] = {
        {{1,1,1},{0,-1,4}}, {{1,1,2},{1,1,1}}, {{1,1,3},{0,1,0}},
        {{0,1,4},{0,0,-1}}, {{1,-1,5},{1,-1,0}}, {{1,-1,0},{1,-1,5}},
    };
    static constexpr int origin=1<<20;
    Word tape=Word(2*origin);
    int state=0, head=origin, lo=origin, hi=origin;
    int firstOne=origin, lastOne=origin-1;
    unsigned long long time=0;
    unsigned long long firstInternalDoubleZero=0;
    unsigned long long firstDoubleZeroAfter48=0;

    void write(int position,int value) {
        if (tape[position]==value) return;
        bool madePair=false;
        if (value) {
            if (firstOne>lastOne) firstOne=lastOne=position;
            else {
                madePair=(position<firstOne-2 || position>lastOne+2);
                firstOne=std::min(firstOne,position);
                lastOne=std::max(lastOne,position);
            }
            tape[position]=1;
        } else {
            tape[position]=0;
            if (position==firstOne)
                while (firstOne<=lastOne && !tape[firstOne]) ++firstOne;
            else if (position==lastOne)
                while (lastOne>=firstOne && !tape[lastOne]) --lastOne;
            else if (firstOne<position && position<lastOne)
                madePair=!tape[position-1] || !tape[position+1];
        }
        if (madePair && !firstInternalDoubleZero) firstInternalDoubleZero=time+1;
        if (madePair && time>=48 && !firstDoubleZeroAfter48) firstDoubleZeroAfter48=time+1;
    }

    bool step() {
        const auto op=table[state][tape[head]];
        if (op.state<0) return false;
        write(head,op.write);
        state=op.state;
        head+=op.shift;
        lo=std::min(lo,head);
        hi=std::max(hi,head);
        ++time;
        check(0<head && head<2*origin-1,"raw replay exceeds allocation");
        return true;
    }

    void load(const Turn& start) {
        const auto [left,right]=tapeOf(start);
        for (int j=static_cast<int>(left.size())-1;j>=0;--j) write(head-1-j,left[j]);
        for (std::size_t j=0;j<right.size();++j) write(head+j,right[j]);
        lo=head-static_cast<int>(left.size());
        hi=head+static_cast<int>(right.size())-1;
    }

    bool reaches(const Turn& target, unsigned long long budget) {
        const auto [left,right]=tapeOf(target);
        while (time<budget && step()) {
            if (state!=0 || !tape[head] || int(left.size())>head ||
                int(right.size())+head>2*origin) continue;
            bool same=true;
            for (int p=lo;p<head-int(left.size());++p)
                if (tape[p]) { same=false; break; }
            if (!same) continue;
            for (std::size_t j=0;j<left.size() && same;++j) same=tape[head-1-j]==left[j];
            if (!same) continue;
            for (std::size_t j=0;j<right.size() && same;++j) same=tape[head+j]==right[j];
            if (!same) continue;
            for (int p=head+int(right.size());p<=hi;++p)
                if (tape[p]) { same=false; break; }
            if (same) return true;
        }
        return false;
    }
};

Turn inverseBirth(const Word& far) {
    check(far.size()>1 && !far.front() && !far.back(),"invalid birth endpoints");
    Word prior;
    bool previous=true;
    for (std::size_t i=0;i+1<far.size();++i) {
        check(!far[i] || !far[i+1],"two adjacent far bits");
        const bool odd=far[i]!=far[i+1];
        prior.push_back(previous!=odd);
        previous=odd;
    }
    return {std::move(prior),std::nullopt,{},far[far.size()-2]!=0,true,true};
}

Turn inverseOrdinaryTurn(const Turn& eo) {
    const Word& wanted=eo.near;
    check(eo.onLastOne && !eo.reservoir && wanted.size()>2 &&
          wanted[0] && !wanted[1] && !wanted.back(),"EO does not have an ordinary inverse here");
    Word before;
    bool previous=true;
    for (std::size_t i=1;i+1<wanted.size();++i) {
        check(!wanted[i] || !wanted[i+1],"two adjacent EO bits");
        const bool odd=wanted[i]!=wanted[i+1];
        before.push_back(previous!=odd);
        previous=odd;
    }
    return {std::move(before),std::nullopt,{},eo.prefix!=previous,true,false};
}

int completion(Turn turn,bool trace) {
    for (int step=0;step<1000;++step) {
        if (!turn.reservoir) return step+1;
        auto move=advance(turn);
        if (trace)
            std::cout << step << '\t' << (turn.onLastOne ? "EO" : "T2") << '\t'
                      << turn.tip << '\t' << bits(turn.near,64) << '\t'
                      << bits(*turn.reservoir,64) << '\t' << bits(turn.frozen,64) << '\t'
                      << move.branch << '\t' << move.end << '\n';
        if (!move.result) return -(step+1);
        turn=std::move(*move.result);
    }
    return 0;
}

void showBirth(const std::string& sample) {
    const Word far=decode(sample);
    const Turn seed=inverseBirth(far);
    const Turn earlier=inverseOrdinaryTurn(seed);
    auto middle=advance(earlier);
    check(middle.result && middle.result->onLastOne && !middle.result->reservoir &&
          middle.result->prefix==seed.prefix && middle.result->near==seed.near,
          "ordinary inverse did not yield the expected EO");
    auto start=advance(seed);
    check(std::string(start.end)=="crossing_birth" && start.result &&
          start.result->reservoir==far && !start.result->prefix && start.result->tip,
          "inverse did not give expected clean birth");
    std::cout << "Initial T word=" << bits(earlier.near,64) << " prefix=" << earlier.prefix
              << " -> EO word=" << bits(seed.near,64) << " prefix=" << seed.prefix
              << " -> clean crossing " << sample << ".\n";
    const int outcome=completion(*start.result,true);
    std::cout << (outcome<0 ? "Undefined crossing bounce index " : "Reservoir gone at crossing index ")
              << (outcome<0 ? -outcome-1 : outcome-1) << ".\n";
    if (outcome<0) {
        Raw raw;
        raw.load(seed);
        while (raw.time<1000000 && raw.step()) {}
        std::cout << "Independent raw execution from the private EO: "
                  << (raw.time<1000000 ? "halted" : "budget hit") << " after " << raw.time
                  << " successful transitions, head " << raw.head-Raw::origin
                  << ", state " << char('A'+raw.state) << ", symbol " << int(raw.tape[raw.head])
                  << ".\n";
    }
}

void searchBirthPair(bool requireRawHalt) {
    struct Witness { std::string bad, good; };
    std::unordered_map<std::string,Witness> seen;
    const auto deadline=Clock::now()+std::chrono::seconds(25);
    for (int n=6;n<=14;++n) {
        for (int body=1;body<(1<<n);body+=2) {
            check(Clock::now()<deadline,"matched birth search wall-clock cap");
            Word far(3,0);
            for (int i=0;i<n;++i) {
                far.push_back((body>>i)&1);
                far.push_back(0);
            }
            const Turn seed=inverseBirth(far);
            const std::string near=bits(seed.near,64);
            if (near.substr(0,6)!="101000") continue;
            const std::string key=std::to_string(seed.near.size())+":"+near.substr(0,7)+":"+
                near.substr(near.size()-7)+":"+std::to_string(seed.prefix)+":"+
                std::to_string(std::count(far.begin(),far.end(),1))+":"+
                std::to_string(std::count(seed.near.begin(),seed.near.end(),1));
            auto start=advance(seed);
            check(std::string(start.end)=="crossing_birth" && start.result &&
                  start.result->reservoir==far && !start.result->prefix && start.result->tip,
                  "search found an invalid inverse");
            const int result=completion(*start.result,false);
            auto& witness=seen[key];
            if (result<0) {
                bool retain=true;
                if (requireRawHalt) {
                    Raw raw;
                    raw.load(seed);
                    while (raw.time<20000 && raw.step()) {}
                    retain=raw.time<20000;
                }
                if (retain) witness.bad=bits(far,64);
            }
            if (result>0) witness.good=bits(far,64);
            if (!witness.bad.empty() && !witness.good.empty()) {
                std::cout << "Matched EO length, ends, prefix and weights: " << key << ".\n";
                showBirth(witness.bad);
                showBirth(witness.good);
                return;
            }
        }
    }
    std::cout << "No matched image pair through 14 far body bits.\n";
}

void privateCrossings(int maxBits) {
    check(0<maxBits && maxBits<=16,"private word budget");
    const auto deadline=Clock::now()+std::chrono::seconds(80);
    for (int lead=1;lead<=3;++lead) {
        int tested=0, lost=0, failures=0, incomplete=0;
        std::string firstLoss, firstFailure;
        for (int n=1;n<=maxBits;++n) {
            for (int body=1;body<(1<<n);body+=2) {
                check(Clock::now()<deadline,"private crossing wall-clock cap");
                Word far(lead,0);
                for (int i=0;i<n;++i) {
                    far.push_back((body>>i)&1);
                    far.push_back(0);
                }
                const std::string witness=bits(far,64);
                Turn turn{{},std::move(far),{},false,true,false};
                bool dropped=false;
                ++tested;
                for (int bounce=0;turn.reservoir;++bounce) {
                    if (bounce==1000) { ++incomplete; break; }
                    if (turn.onLastOne && !dropped) {
                        ++lost;
                        dropped=true;
                        if (firstLoss.empty()) firstLoss=witness+"@"+std::to_string(bounce);
                    }
                    auto move=advance(turn);
                    if (!move.result) {
                        ++failures;
                        if (firstFailure.empty())
                            firstFailure=witness+"@"+std::to_string(bounce);
                        break;
                    }
                    turn=std::move(*move.result);
                }
            }
        }
        std::cout << "Private clean r=1 births, lead " << lead << ": " << tested
                  << " tested, " << lost << " reached EO with a reservoir, " << failures
                  << " undefined, " << incomplete << " incomplete; first losses " << firstLoss
                  << "; first failure " << firstFailure << ".\n";
    }
}

int main(int argc,char** argv) try {
    if (argc==2 && std::string(argv[1])=="--birth-pair") {
        searchBirthPair(false);
        return 0;
    }
    if (argc==2 && std::string(argv[1])=="--halt-pair") {
        searchBirthPair(true);
        return 0;
    }
    if (argc==3 && std::string(argv[1])=="--birth") {
        showBirth(argv[2]);
        return 0;
    }
    if (argc==3 && std::string(argv[1])=="--private") {
        privateCrossings(std::stoi(argv[2]));
        return 0;
    }
    check(argc==4,"usage: pascal_replay list-steps seconds-cap events.tsv");
    const int total=std::stoi(argv[1]), cap=std::stoi(argv[2]);
    check(0<total && total<=1000000 && 0<cap && cap<=540,"invalid bounded replay");
    const auto deadline=Clock::now()+std::chrono::seconds(cap);
    std::ofstream out(argv[3]);
    check(out.good(),"cannot open event output");
    out << "step\tright_turn_index\tform\tbranch\tend\ttip\tprefix\tnear_len\tfar_len\tfrozen_len\tnear_prefix"
           "\tfar_prefix\tfrozen_head\tfrozen_tail\tabsorb\twitnesses\tnext_tip\tnext_far"
           "\tnext_near_prefix\tnext_far_prefix\n";
    Turn turn{{1,0,1,0,0,0},std::nullopt,{},true,true,true};
    Raw raw;
    check(raw.reaches(turn,49) && raw.time==48,"initial raw anchor disagrees");
    int plain=0,crossing=0,last=0,unclean=0,births=0,blankCrossings=0,witnessless=0;
    int lostLastOne=0, maxLen=0, rawChecked=0, rightTurnIndex=0;
    for (int i=0;i<total;++i) {
        check(Clock::now()<deadline,"list replay exceeded hard time cap");
        if (turn.onLastOne) ++last;
        else if (turn.reservoir) ++crossing;
        else ++plain;
        if (turn.reservoir && !cleanFar(*turn.reservoir)) ++unclean;
        const int length=static_cast<int>(turn.near.size() +
                           (turn.reservoir ? turn.reservoir->size() : 0));
        maxLen=std::max(maxLen,length);
        const bool blankCross=turn.reservoir && (turn.onLastOne || !turn.tip);
        int witness=-1;
        if (blankCross && !turn.onLastOne) {
            ++blankCrossings;
            witness=witnesses(turn.frozen);
            if (!witness) ++witnessless;
        }
        auto move=advance(turn);
        const std::string end=move.end;
        if (end=="crossing_birth") ++births;
        if (turn.onLastOne && turn.reservoir) ++lostLastOne;
        const bool key=turn.onLastOne || end=="crossing_birth" ||
                       (turn.reservoir && (!move.result || !move.result->reservoir)) ||
                       (blankCross && !turn.onLastOne && !witness);
        if (key || !move.result) {
            Word tail(turn.frozen.end()-std::min<std::size_t>(32,turn.frozen.size()),turn.frozen.end());
            out << i << '\t' << rightTurnIndex << '\t'
                << (turn.onLastOne ? "EO" : turn.reservoir ? "T2" : "T")
                << '\t' << move.branch << '\t' << move.end << '\t' << turn.tip << '\t'
                << turn.prefix << '\t' << turn.near.size() << '\t'
                << (turn.reservoir ? static_cast<int>(turn.reservoir->size()) : -1) << '\t'
                << turn.frozen.size() << '\t' << bits(turn.near,64) << '\t'
                << (turn.reservoir ? bits(*turn.reservoir,64) : "") << '\t'
                << bits(turn.frozen,32) << '\t' << bits(tail,32) << '\t' << move.absorbed << '\t'
                << witness << '\t' << (move.result ? static_cast<int>(move.result->tip) : -1) << '\t'
                << (move.result && move.result->reservoir ?
                    static_cast<int>(move.result->reservoir->size()) : -1) << '\t'
                << (move.result ? bits(move.result->near,64) : "") << '\t'
                << (move.result && move.result->reservoir ?
                    bits(*move.result->reservoir,64) : "") << '\n';
        }
        check(move.result.has_value(),"astep became undefined");
        if (i<1000) {
            check(raw.reaches(*move.result,10000000),"raw/list lockstep disagrees");
            ++rawChecked;
        }
        if (end!="crossing_birth" && end!="end_rebuild") ++rightTurnIndex;
        turn=std::move(*move.result);
    }
    std::cout << "Raw anchor at step 48. Checked " << rawChecked << " consecutive list transitions "
              << "against the raw tape through raw step " << raw.time << ".\n"
              << "First interior double zero in that raw prefix (0 if none): "
              << raw.firstInternalDoubleZero << "; first one formed after the step-48 anchor: "
              << raw.firstDoubleZeroAfter48 << ".\n"
              << "List steps: " << total << "; T/T2/EO " << plain << '/' << crossing << '/' << last
              << "; max zone " << maxLen << ".\n"
              << "Crossing births: " << births << "; EO with far part: " << lostLastOne
              << "; unclean far parts: " << unclean << ".\n"
              << "Blank-ended T2: " << blankCrossings << "; witnessless: " << witnessless << ".\n";
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
