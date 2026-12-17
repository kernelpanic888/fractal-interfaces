// Build each finite graph from the eight rules in table.txt.
// Each endpoint is a base-five address, stored as a zero-based integer.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Verification requires assertions. Compile without -DNDEBUG."
#endif

struct EdgeRule { int i, a, j, b; };
using Edge = std::uint64_t;
std::vector<int> parent;

int root(int x) {
    while (parent[x] >= 0) {
        const int y = parent[x];
        if (parent[y] >= 0) parent[x] = parent[y];
        x = y;
    }
    return x;
}

int main() {
    std::array<EdgeRule, 8> rules;
    for (auto& r : rules) {
        if (!(std::cin >> r.i >> r.a >> r.j >> r.b)) return 1;
        for (int digit : {r.i, r.a, r.j, r.b}) assert(0 <= digit && digit < 5);
    }
    std::vector<Edge> prior;
    int vertices = 1;
    for (int n = 0; n <= 10; ++n, vertices *= 5) {
        int components = vertices;
        parent.assign(vertices, -1);
        std::vector<Edge> edges;
        edges.reserve(2 * (vertices - 1));
        for (int tail = 1; tail < vertices; tail *= 5) {
            // A suffix of repeated digit d has value d * (5^m - 1) / 4.
            const int suffix = (tail - 1) / 4;
            for (int base = 0; base < vertices; base += tail * 5) {
                for (auto r : rules) {
                    int a = base + tail * r.i + suffix * r.a;
                    int b = base + tail * r.j + suffix * r.b;
                    if (a > b) std::swap(a, b);
                    assert(0 <= a && a < b && b < vertices);
                    edges.push_back((Edge(a) << 32) | Edge(b));
                    int x = root(a), y = root(b);
                    if (x != y) {
                        if (parent[x] > parent[y]) std::swap(x, y);
                        parent[x] += parent[y];
                        parent[y] = x;
                        --components;
                    }
                }
            }
        }
        std::sort(edges.begin(), edges.end());
        assert(std::adjacent_find(edges.begin(), edges.end()) == edges.end());
        assert(components == 1 && -parent[root(0)] == vertices);
        assert(edges.size() == 2u * (vertices - 1));
        if (n > 0) {
            // Forget the last digit, discard collapsed edges, compare all others.
            std::vector<Edge> collapsed;
            collapsed.reserve(prior.size());
            for (Edge z : edges) {
                Edge x = (z >> 32) / 5, y = std::uint32_t(z) / 5;
                if (x != y) collapsed.push_back((x << 32) | y);
            }
            std::sort(collapsed.begin(), collapsed.end());
            assert(collapsed == prior);
        }
        std::cout << n << "  V=" << vertices << "  E=" << edges.size()
                  << "  components=" << components
                  << "  beta1=" << edges.size() + components - vertices
                  << "  no loops or parallel edges, projection OK" << std::endl;
        prior = std::move(edges);
    }
}
