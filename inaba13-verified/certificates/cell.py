"""Propose a rational proof for a single representative. Print a Lean module.
Floating point is used only to suggest subdivision points. Each resulting
inequality is checked on rationals and the Lean kernel does its own checks.
"""
import argparse
import math
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path

ONE = F(1)
HALF = F(1, 2)
C = F(79, 75)
SCALE = 10**12


def up(x):
    return F(math.ceil(x*SCALE), SCALE)


def lean(x):
    if x.denominator == 1:
        return str(x)
    return f"({x.numerator}/{x.denominator})"


@lru_cache(None)
def primitive(t):
    return sum(F(-1, 3)**j*t**(2*j+1)/(2*j+1) for j in range(30))


def cost(p, q, d, e, f, a, b):
    return (d*(b-a) + e*(primitive(b)-primitive(a))
            + abs(e)*F(1, 3)**30*(b-a) + f*(b-a)/((p+q*a)*(p+q*b)))


def quad(a, b, p, q, k, h):
    u, v, w = k*q*q-h/3, k*p*q, k*p*p-h
    def ok(t):
        return (u*t+2*v)*t+w >= 0
    return (ok(a) and ok(b) and (u <= 0 or u*a+v >= 0 or u*b+v <= 0 or v*v <= u*w))


def hints(p, q, k, h):
    u, v, w = map(float, (k*q*q-h/3, k*p*q, k*p*p-h))
    z = v*v-u*w
    if z < 0:
        return []
    if u == 0:
        return [] if v == 0 else [-w/(2*v)]
    return [(-v-math.sqrt(z))/u, (-v+math.sqrt(z))/u]


def row(x, y, delta):
    cuts = {-ONE, F(-2,5), F(2,5), ONE}
    def add(t):
        if -1 < t < 1:
            for l in (math.floor(t*10**9)-1, math.ceil(t*10**9)+1):
                if abs(l) < 10**9:
                    cuts.add(F(l,10**9))

    near, small, lines = [], [], [(ONE,F(0))]
    for i in range(-2,3):
        for j in range(-2,3):
            a,b = 2*i+j-x,j-y
            s = a*a+3*b*b
            if s > F(25,4):
                continue
            p,q = 2*a,2*b
            h = (s+2*delta)**2
            if p+abs(q) >= s+2*delta:
                near.append((i,j,p,q,h))
                for t in hints(p,q,ONE,h):
                    add(t)
            d = s-F(12,5)*delta
            if d <= 0:
                small.append((p,q))
                if q:
                    add((-4*delta-p)/q)
            elif p+abs(q) > d:
                p,q = p/d,q/d
                for t in hints(p,q,C,ONE)+hints(p,q,ONE,ONE):
                    add(t)
                for r,w in lines:
                    if q != w:
                        add((r-p)/(q-w))
                lines.append((p,q))

    def method(a,b):
        for i,j,p,q,h in near:
            if min(p+q*a,p+q*b)>=0 and quad(a,b,p,q,ONE,h):
                return ('skip',i,j)
        cap = abs(a+b)<=F(4,5)
        if all(max(p+q*a,p+q*b)<=-4*delta for p,q in small):
            u = max(p+q*a for p,q in lines)
            v = max(p+q*b for p,q in lines)
            q=(v-u)/(b-a)
            p=u-q*a
            if quad(a,b,p,q,C,ONE):
                return ('direct',cap,p,q,F(6))
            if quad(a,b,p,q,-C,-ONE):
                return ('direct',cap,p,q,HALF)
        return ('basic',cap)

    def fee(m,a,b):
        if m[0]=='skip':
            return (b-a)*HALF
        alpha,beta=(ONE,F(0)) if m[1] else (F(0),C)
        if m[0]=='basic':
            return cost(ONE,F(0),HALF+6*alpha,6*beta-6,F(0),a,b)
        _,_,p,q,r=m
        return cost(p,q,HALF+r*alpha,r*beta,-r,a,b)

    panels=[]
    z=sorted(cuts)
    for a,b in zip(z,z[1:]):
        m=method(a,b)
        if m[0]=='direct' and fee(m,a,b)>fee(('basic',m[1]),a,b):
            m=('basic',m[1])
        if panels and panels[-1][2]==m:
            a=panels.pop()[0]
        panels.append((a,b,m))
    out=[]
    total=F(0)
    for a,b,m in panels:
        w=up(fee(m,a,b))
        total+=w
        if m[0]=='skip':
            op=f".exclude ({m[1]}) ({m[2]})"
        else:
            op=f".{m[0]} {str(m[1]).lower()}"
            for t in m[2:]:
                op+=f" ({lean(t)})"
        out.append(f"⟨{lean(b)}, {op}, {lean(w)}⟩")
    return total, "⟨[\n    "+",\n    ".join(out)+f"], {lean(total)}⟩"


def generate(L,d,i,j,target=None):
    assert L>0 and 0<=j<=i and 2*i+j<=L
    x,y=F(2*i+j,L),F(j,L)
    e=F(d+223,128*L)
    assert 0<e<=F(1,20)
    rows=[]
    for _ in range(6):
        rows.append(row(x,y,e))
        x,y=(x+3*y)/2,(y-x)/2
    tight=math.ceil((sum(v for v,r in rows)/6-1)*10**7)
    if target is None:
        target=tight
    if target<tight:
        raise ValueError(f"bound {tight} exceeds the proposed weight {target}")
    print(f"""import Inaba13.RatBook

namespace Inaba13.Reflect.Examples
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- (L,d,i,j) = ({L},{d},{i},{j}). The certified upper numerator is {target}.
def sample : Cert := ⟨{target},""")
    print(",\n".join("  "+r for v,r in rows)+"⟩")
    print(f"""
def c : Pt := ⟨{lean(x)}, {lean(y)}⟩
def err : ℚ := {lean(e)}
theorem accepted : check c err sample = true := by decide +kernel
theorem result : Inaba13.envelopeMean c.val err ≤ ({target}:ℝ)/10000000 := by
  have hc : ‖c.val‖ ≤ 1.2 := by
    have hs := c.sq_val
    norm_num [c,Pt.sq] at hs ⊢
    nlinarith
  have hh := check_sound hc (by norm_num [err]) (by norm_num [err]) accepted
  norm_num [sample] at hh ⊢
  exact hh
end Inaba13.Reflect.Examples""")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    for arg in ("L","d","i","j"):
        p.add_argument(arg,type=int)
    p.add_argument("--target",type=int)
    p.add_argument("--weights",type=Path)
    a=p.parse_args()
    if a.weights:
        offset=3*(a.i*(a.L//3+1)+a.j)
        with a.weights.open("rb") as f:
            f.seek(offset)
            raw=f.read(3)
        if len(raw)!=3 or raw==b"\xff"*3:
            p.error("this representative has no weight in the supplied file")
        a.target=int.from_bytes(raw,"little")-5000000
    generate(a.L,a.d,a.i,a.j,a.target)
