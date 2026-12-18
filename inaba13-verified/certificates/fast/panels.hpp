// Propose piecewise bounds for six rotations of a lattice representative.
// Floating-point choices here only affect the size and success of a proposal.
// The Lean verifier recomputes fees and certifies geometry using Nat arithmetic.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <gmpxx.h>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
namespace prop {
inline int penalty = 2100;
using ld = long double;
using I = long long;
using Z = __int128_t;
constexpr I P = 2621440, T = 2 * P, S = 10000000;
int hlat[] = {-1, 1, 3, 0, 2, -1, 1, 3};
int jlat[] = {-1, -1, -1, 0, 0, 1, 1, 1};
struct Line {
  Z a, b, c, d, ext;
  Z dot(I t) const { return a + b * t; }
  // If the direction lies strictly in the forbidden arc of a unit disk.
  bool skip(I t) const {
    Z e = dot(t);
    return e > 0 && (ld)e * e * 3 * P * P > (ld)c * c * (3 * P * P + t * t) * (1 + 1.e-16L);
  }
  // Least candidate endpoint for the affine upper bound on inverse radius.
  I roof(I t) const {
    Z v = dot(t);
    if (d <= 0)
      return v <= -ext ? 0 : 2 * S;
    return (max(Z(0), v) * S + d - 1) / d;
  }
  template <class F> void roots(Z den, double scale, F push) const {
    if (!den)
      return;
    double u = (double)a / den, v = ((double)b * P) / den;
    double r = scale * v * v - 1. / 3, s = scale * v * u, q = scale * u * u - 1;
    double delta = s * s - r * q;
    if (delta < 0)
      return;
    auto add = [&](double t) {
      if (t >= -1.00005 && t <= 1.00005 && u + v * t > 0)
        push(t * P);
    };
    if (r != 0) {
      add((-s - sqrt(delta)) / r);
      add((-s + sqrt(delta)) / r);
    } else if (s != 0)
      add(-q / (2 * s));
  }
};
struct Piece {
  int a, b, k;
  ld price;
};
struct Face {
  Line lines[8];
  int active[8], n = 0;
  vector<Piece> pieces;
  ld subtotal = 0;
  Face(I X, I Y, I L, I h) {
    assert(L <= 49000 && h < 10000);
    for (int k = 0; k < 8; k++) {
      I x = hlat[k] * L - X, y = jlat[k] * L - Y;
      I ss = x * x + 3 * y * y;
      auto &l = lines[k];
      l = {Z(1280) * L * P * x, Z(1280) * L * y, Z(P) * (640 * ss + 10 * h * L),
           Z(P) * (640 * ss - 12 * h * L), Z(P) * 20 * h * L};
      if (l.a + P * (l.b < 0 ? -l.b : l.b) > (l.d > 0 ? l.d : -l.ext))
        active[n++] = k;
    }
  }
  I roof(I t) const {
    I m = S;
    for (int i = 0; i < n; i++)
      m = max(m, lines[active[i]].roof(t));
    return m;
  }
  struct Val {
    I basic, safe;
    bool ok;
  };
  Val value(I a, I b) const {
    ld x = ld(3 * P * P + a * b), y = P * (b - a);
    I up = I(3 * S * ld(P) * P * (5 * x * x + 4 * y * y) / (x * (5 * x * x + 9 * y * y))) + 1;
    I down = I(3 * S * ld(P) * P * x / (x * x + y * y));
    I basic = 75 * S + min(900 * S - 900 * down, 48 * up);
    I m = roof(a), v = roof(b);
    if (max(m, v) > S * 3 / 2)
      return {basic, basic, true};
    auto diff = [](I a, I b, I m, I n) {
      return Z(79) * P * P * m * n - Z(25) * S * S * (3 * P * P + a * b);
    };
    bool hi = diff(a, a, m, m) >= 0 && diff(b, b, v, v) >= 0;
    bool lo = diff(a, a, m, m) <= 0 && diff(b, b, v, v) <= 0 && diff(a, b, m, v) <= 0;
    if (!(hi || lo))
      return {basic, basic, false};
    I safe = 75 * S + (hi ? 12 : 1) * (min(75 * S, 79 * up) - 75 * I(Z(S) * S * S / (m * v)));
    return {basic, safe, true};
  }
  void add(int a, int b, int k, I v) {
    if (a >= b)
      return;
    if (!pieces.empty() && k == pieces.back().k) {
      auto &p = pieces.back();
      if (k == 0 || k == 1) {
        auto val = value(p.a, b);
        I q = k == 0 ? val.basic : val.safe;
        if (ld(q) * (b - p.a) <=
            p.price * (p.b - p.a) + ld(v) * (b - a) + ld(200) * (b - p.a)) {
          subtotal += ld(q) * (b - p.a) - p.price * (p.b - p.a);
          p.b = b;
          p.price = q;
          return;
        }
      } else {
        p.b = b;
        subtotal += ld(v) * (b - a);
        return;
      }
    }
    subtotal += ld(v) * (b - a);
    pieces.push_back({a, b, k, ld(v)});
  }
  void regular(int a, int b, int depth) {
    if (a >= b)
      return;
    auto q = value(a, b);
    if (depth < 13 && ((!q.ok && b - a > 30) || b - a > P * .34)) {
      int m = (a + b) / 2;
      regular(a, m, depth + 1);
      regular(m, b, depth + 1);
    } else if (q.safe < q.basic)
      add(a, b, 1, q.safe);
    else
      add(a, b, 0, q.basic);
  }
  void open(int lo, int hi) {
    if (lo >= hi)
      return;
    vector<int> z = {lo, hi};
    auto push = [&](int t) {
      if (lo < t && t < hi)
        z.push_back(t);
    };
    auto root = [&](double x) {
      if (x > lo - 2. && x < hi + 2.) {
        push(int(x) - 2);
        push(int(x) + 3);
      }
    };
    push(-2 * P / 5);
    push(2 * P / 5);
    for (int i = 0; i < n; i++) {
      auto l = lines[active[i]];
      if (l.d <= 0) {
        if (l.b != 0)
          root((-l.ext - double(l.a)) / l.b);
        continue;
      }
      if (l.b != 0)
        root((l.d - double(l.a)) / l.b);
      l.roots(l.d, 1., root);
      l.roots(l.d, 79. / 75, root);
      for (int j = 0; j < i; j++) {
        auto r = lines[active[j]];
        if (r.d <= 0)
          continue;
        ld x = ld(l.a) * r.d - ld(r.a) * l.d, y = ld(l.b) * r.d - ld(r.b) * l.d;
        if (y != 0)
          root(-x / y);
      }
    }
    sort(z.begin(), z.end());
    for (size_t i = 1; i < z.size(); i++)
      regular(z[i - 1], z[i], 0);
  }
  // Merge consecutive pieces by dynamic programming. The penalty trades
  // slack in the estimated bound for a smaller certificate.
  void minimize() {
    if (!penalty)
      return;
    int n = pieces.size();
    vector<ld> best(n + 1);
    vector<Piece> choice(n);
    vector<int> prev(n);
    for (int h = 0; h < n; h++) {
      const auto &a = pieces[h];
      if (a.k >= 2) {
        prev[h] = h;
        choice[h] = a;
        best[h + 1] = best[h] + a.price * (a.b - a.a);
        continue;
      }
      best[h + 1] = 1.e38;
      for (int j = h; j >= 0 && pieces[j].k <= 1; j--) {
        int x = pieces[j].a, y = a.b;
        auto v = value(x, y);
        for (int k = 0; k < 2; k++) {
          ld cost = k == 1 ? v.safe : v.basic;
          ld z = best[j] + (y - x) * cost + ld(penalty) * P * (k == 1 ? 6 : 1);
          if (z < best[h + 1]) {
            best[h + 1] = z;
            prev[h] = j;
            choice[h] = {x, y, k, cost};
          }
        }
      }
    }
    pieces.clear();
    subtotal = 0;
    for (int i = n; i > 0; i = prev[i - 1]) {
      auto p = choice[i - 1];
      pieces.push_back(p);
      subtotal += p.price * (p.b - p.a);
    }
    reverse(pieces.begin(), pieces.end());
  }
  void plan() {
    vector<array<int, 3>> intervals;
    for (int k = 0; k < 8; k++) {
      auto &l = lines[k];
      if (l.a + P * (l.b < 0 ? -l.b : l.b) < l.c)
        continue;
      int a = P + 1, b = -P - 1;
      auto mark = [&](I t) {
        if (t >= -P && t <= P && l.skip(t)) {
          a = min(a, int(t));
          b = max(b, int(t));
        }
      };
      mark(-P);
      mark(P);
      l.roots(l.c, 1., [&](double x) {
        for (int j = -2; j <= 2; j++)
          mark(int(x) + j);
      });
      if (a < b)
        intervals.push_back({a, b, k});
    }
    sort(intervals.begin(), intervals.end());
    int t = -P;
    for (auto [a, b, k] : intervals) {
      if (t < a)
        open(t, a);
      add(max(a, t), b, 2 + k, 75 * S);
      t = max(t, b);
    }
    open(t, P);
    minimize();
    assert(pieces.size() < 256);
  }
  // Bits are consumed from least to most significant by Frame.run.
  void pack(mpz_class &w, int &shift) {
    w += mpz_class((unsigned long)pieces.size()) << shift;
    shift += 8;
    for (auto &p : pieces) {
      w += mpz_class((unsigned long)((P + p.b) + (I(p.k) << 23))) << shift;
      shift += 27;
    }
  }
};
struct Proposal {
  int L, h, i, j;
  int counts[3] = {};
  int weight = 0, bits = 0;
  mpz_class w;
  Proposal(int L, int h, int i, int j, bool pack = true) : L(L), h(h), i(i), j(j) {
    int x = 2 * i + j, y = j;
    assert(0 <= j && j <= i && x <= L);
    ld amount = 0;
    for (int a = 0; a < 6; a++) {
      Face f(x, y, L, h);
      f.plan();
      amount += f.subtotal;
      if (pack)
        f.pack(w, bits);
      for (auto &p : f.pieces)
        counts[min(p.k, 2)]++;
      int u = (x + 3 * y) / 2, v = (y - x) / 2;
      x = u;
      y = v;
    }
    weight = ceil(amount / (900 * P));
  }
};
} // namespace prop
