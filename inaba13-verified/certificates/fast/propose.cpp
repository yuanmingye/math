// Optional certificate search. Input is the fixed plan.txt, one grid at a time.
// Output files contain i, j, suggested fee, and the packed proof witness.
#include "panels.hpp"
#include <unordered_map>
using namespace std;
using I = long long;
using Z = __int128_t;
constexpr I U = 1LL << 32;

// Same integer directions as those certified in RaySound.lean.
struct Cell {
  I u, v;
};
vector<Cell> angles(int m) {
  constexpr I C = 1000000000000000LL;
  constexpr I Pi = 3141592653589793LL;
  constexpr I InvRoot3 = 577350269189625LL;
  vector<Cell> w(m);
  for (int k = 0; k < m; k++) {
    // x = midpoint of angular bin, scaled by C, with error < 2/C.
    I x = I(Z(Pi) * (2 * k + 1) / (12LL * m));
    assert(0 < x && x < 53 * C / 100);
    I term = C, co = C, si = 0;
    for (I j = 1; j <= 18; j++) {
      term = I(Z(term) * x / (C * j));
      (j % 2 ? si : co) += (j % 4 < 2 ? term : -term);
    }
    I b = I(Z(si) * InvRoot3 / C);
    I a = (co - b) / 2;
    assert(0 <= a && a <= C && 0 <= b && b <= C);
    w[k] = {I(Z(a) * U / C), I(Z(b) * U / C)};
  }
  return w;
}

struct Row {
  int code, K, q, goal;
  vector<int> ix;
};
inline int key(int L, int u, int v) {
  if (u < v)
    swap(u, v);
  int a, b;
  if (2 * u + v <= L)
    a = u, b = v;
  else if (2 * v + u >= 2 * L)
    a = L - v, b = L - u;
  else if (v <= L - u)
    a = L - u - v, b = v;
  else
    a = L - u, b = u + v - L;
  if (a < b)
    swap(a, b);
  return a * L + b;
}
int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "Usage: propose PREFIX < plan.txt\n");
    return 1;
  }
  int L, h, penalty, m;
  while (cin >> L >> h >> penalty >> m) {
    prop::penalty = penalty;
    unordered_map<int, int> data;
    vector<Row> rows;
    int jtotal = 0;
    for (int k = 0; k < m; k++) {
      int p, n, s, K, goal;
      if (!(cin >> p >> n >> s >> K >> goal))
        return 1;
      auto rays = angles(2 * K);
      for (int i = 0; i < n; i++) {
        int q = p + i * s + (s - 1) / 2;
        Row r{k, K, q, goal, {}};
        r.ix.reserve(2 * K);
        for (auto [x, y] : rays) {
          // Floors of the three linear forms cutting out Voronoi cells.
          assert(x >= y);
          I t = 2 * q + 1;
          I a = t * (2 * x + y) / (2 * U);
          I b = t * (x + 2 * y) / (2 * U);
          I z = t * (x - y) / (2 * U);
          int u = (a + z + 2) / 3 % L, v = (b + 1 - z) / 3 % L;
          int c = key(L, u, v);
          r.ix.push_back(c);
          data.emplace(c, 0);
        }
        rows.emplace_back(move(r));
        jtotal += 2 * K;
      }
    }
    vector<int> keys;
    for (auto p : data)
      keys.push_back(p.first);
    sort(keys.begin(), keys.end());
    int n = keys.size();
    vector<int> val(n);
    vector<string> packs(n);
    I bits = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : bits)
    for (int i = 0; i < n; i++) {
      auto c = keys[i];
      prop::Proposal r(L, h, c / L, c % L, true);
      val[i] = r.weight;
      packs[i] = r.w.get_str(16);
      bits += 27LL * (r.counts[0] + r.counts[1] + r.counts[2]) + 48;
    }
    for (int i = 0; i < n; i++)
      data[keys[i]] = val[i];
    printf("T %d %d n=%d count=%d bits=%lld\n", L, h, n, jtotal, bits);
    {
      string f = string(argv[1]) + "-" + to_string(L) + "-" + to_string(h) + ".dat";
      FILE *fp = fopen(f.c_str(), "w");
      assert(fp);
      for (int i = 0; i < n; i++)
        fprintf(fp, "%d %d %d %s\n", keys[i] / L, keys[i] % L, val[i], packs[i].c_str());
      if (fclose(fp) != 0)
        return 1;
    }
    int a = -1, mx = -999999999, qm = 0, fail = 0;
    for (auto &r : rows) {
      if (a != r.code) {
        a = r.code;
        mx = -999999999;
        fail = 0;
      }
      I sum = 0;
      for (int w : r.ix)
        sum += data[w];
      int cost = (sum + 2 * r.K - 1) / (2 * r.K) - 10000000;

      if (cost > mx) {
        mx = cost;
        qm = r.q;
      }
      if (cost > r.goal)
        fail++;
      if (&r == &rows.back() || ((&r) + 1)->code != a) {
        printf("  %d K=%d max=%d q=%d r=%.7f goal=%d slack=%d failures=%d\n", a, r.K, mx, qm,
               (qm + .5) / L, r.goal, r.goal - mx, fail);
      }
    }
    fflush(stdout);
  }
}
