// For each ordered pair x,y, enumerate all possible third words directly.
// On x&y the third word is 1. On x^y it is 0. Elsewhere it is free.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

int main() {
    constexpr int m = 1 << 15;
    std::vector<std::pair<int,int>> words;
    std::array<unsigned, m> labels{};
    for (int g = 0; g < 16; ++g) {
        std::ifstream file(std::to_string(g) + ".txt");
        if (!file) throw std::runtime_error("missing edge list");
        int x;
        while (file >> x) {
            if (x < 0 || x >= m || (labels[x] & (1u << g)))
                throw std::runtime_error("invalid edge");
            words.emplace_back(g,x);
            labels[x] |= 1u << g;
        }
        if (!file.eof()) throw std::runtime_error("bad input");
    }
    std::uint64_t count[16][16][16]{};
    for (auto [a,x] : words) for (auto [b,y] : words) {
        int free_bits = (m-1) ^ (x|y);
        for (int t = free_bits; ; t = (t-1) & free_bits) {
            unsigned v = labels[(x&y)|t];
            while (v) {
                ++count[a][b][__builtin_ctz(v)];
                v &= v-1;
            }
            if (!t) break;
        }
    }
    for (int a=0;a<16;++a) for (int b=0;b<16;++b) for (int c=0;c<16;++c)
        std::cout << a << ' ' << b << ' ' << c << ' ' << count[a][b][c] << '\n';
}
