import Mathlib.Data.Int.Basic

namespace Inaba13.Cone

def D : ℤ := 16384
def N : ℤ := 1000000

structure Box where
  a : ℤ
  b : ℤ
  l : ℤ
  h : ℤ

structure Profile where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  x : ℤ
  xmax : ℤ
  y : ℤ
  z : ℤ
  lo : ℤ
  hi : ℤ
  low : ℤ
  high : ℤ

def corner (a b p q : ℤ) := min (min (a*p) (a*q)) (min (b*p) (b*q))
def make (v : Box) (p q r s : ℤ) : Profile :=
  ⟨p,q,r,s,corner v.a v.b p r,-corner v.a v.b (-p) (-r),corner v.a v.b q s,-corner v.a v.b (-q) (-s),
    v.a*(D^2 + 3*v.l^2)-3*D, v.b*(D^2+3*v.h^2)+2*D,
    v.a^2*(D^2+3*v.l^2)-3*D,v.b^2*(D^2+3*v.h^2)+2*D⟩

def side (u : Profile) (w t : ℤ) := 4*D^4+D^2*u.x+D*w*t
def sideHi (u : Profile) (w t : ℤ) := 4*D^4+D^2*u.xmax+D*w*t
def up (u : Profile) := 4*D^4+2*D^2*u.xmax+u.high
def down (u : Profile) := 4*D^4+2*D^2*u.x+u.low
def outside (u : Profile) (a b : ℤ) :=
  D*min (min (u.p*D+u.q*a) (u.p*D+u.q*b)) (min (u.r*D+u.s*a) (u.r*D+u.s*b))
def inside (u : Profile) (a b : ℤ) :=
  D*max (max (u.p*D+u.q*a) (u.p*D+u.q*b)) (max (u.r*D+u.s*a) (u.r*D+u.s*b))

def nearMin (u : Profile) (a b : ℤ) :=
  min (min (sideHi u u.y a) (sideHi u u.y b)) (min (sideHi u u.z a) (sideHi u u.z b))
def nearMax (u : Profile) (a b : ℤ) :=
  max (max (side u u.y a) (side u u.y b)) (max (side u u.z a) (side u u.z b))

def safe (u : Profile) (a b m : ℤ) : Prop :=
  N ≤ m ∧ inside u a b ≤ u.lo ∧ N*nearMax u a b ≤ m*down u ∧
  N*(2*D^3*(D+b)+D^2*u.x+D*u.y*b) ≤ m*(4*D^4+D^2*(u.x+3*u.y)+u.low) ∧
  N*(2*D^3*(D-a)+D^2*u.x+D*u.z*a) ≤ m*(4*D^4+D^2*(u.x-3*u.z)+u.low)
instance (u a b m) : Decidable (safe u a b m) := by unfold safe; infer_instance

def small (a b : ℤ) := if a*b ≤ 0 then 0 else min (a^2) (b^2)
def big (a b : ℤ) := max (a^2) (b^2)
def lowDen (a b : ℤ) := 3*D^2 + big a b
def hiDen (a b : ℤ) := 3*D^2 + small a b
def midDen (a b : ℤ) := 12*D^2 + (a+b)^2

def basic (a b w : ℤ) : Prop :=
  12*N*big a b ≤ (2*w-N)*lowDen a b ∨
  48*N*3*D^2 ≤ 75*(2*w-N)*hiDen a b
instance (a b w) : Decidable (basic a b w) := by unfold basic; infer_instance

def rate (k : ℕ) (a b m w : ℤ) : Prop :=
  if k ≤ 4 then
    75*lowDen a b*N^2 ≤ 79*3*D^2*m^2 ∧
    (if k ≤ 3 then 12*N*(m^2-N^2) ≤ (2*w-N)*m^2
      else 12*N*(79*12*D^2*m^2-75*midDen a b*N^2) ≤ 75*(2*w-N)*midDen a b*m^2)
  else if k = 5 then
    79*3*D^2*m^2 ≤ 75*hiDen a b*N^2 ∧
    N*(79*12*D^2*m^2-75*midDen a b*N^2) ≤ 75*(2*w-N)*midDen a b*m^2
  else
    75*hiDen a b*N^2 ≤ 79*3*D^2*m^2 ∧
    12*N*(79*3*D^2*m^2-75*hiDen a b*N^2) ≤ 75*(2*w-N)*hiDen a b*m^2
instance (k a b m w) : Decidable (rate k a b m w) := by unfold rate; infer_instance

def accepted (u : Profile) (a b : ℤ) (k : ℕ) (m w : ℤ) : Prop :=
  if k = 0 then 2*w = N ∧ (6*D^2+big a b)*u.hi ≤ 6*D^2*outside u a b
  else if k = 1 then 2*w = N ∧ (6*D^2+big a b)*up u ≤ 6*D^2*nearMin u a b
  else if k = 2 then basic a b w
  else safe u a b m ∧ rate k a b m w
instance (u a b k m w) : Decidable (accepted u a b k m w) := by unfold accepted; infer_instance

structure Panel where
  b : ℤ
  k : ℕ
  m : ℤ
  w : ℤ

def scan (u : Profile) (l : List Panel) (a : ℤ) (z : ℤ) : Bool :=
  l.foldr (fun p f a z =>
    decide (a ≤ p.b ∧ p.b ≤ D ∧ accepted u a p.b p.k p.m p.w) &&
      f p.b (z+(p.b-a)*p.w)) (fun a z => decide (a = D ∧ z ≤ 0)) a z

def row (u : Profile) (l : List Panel) (z : ℤ) := scan u l (-D) (-z)

structure Pass where
  l : List Panel
  z : ℤ

def good (v : Box) (p q r s : ℤ) (c : Pass) := row (make v p q r s) c.l c.z

def check (v : Box) (a b c d e f : Pass) : Bool :=
  decide (1 ≤ v.a ∧ 0 ≤ v.l ∧ a.z+b.z+c.z+d.z+e.z+f.z ≤ 6*D*1012900) &&
  good v (2*D) (2*v.l) (2*D) (2*v.h) a &&
  good v (D+3*v.l) (v.l-D) (D+3*v.h) (v.h-D) b &&
  good v (-D+3*v.l) (-v.l-D) (-D+3*v.h) (-v.h-D) c &&
  good v (-2*D) (-2*v.l) (-2*D) (-2*v.h) d &&
  good v (-D-3*v.l) (D-v.l) (-D-3*v.h) (D-v.h) e &&
  good v (D-3*v.l) (v.l+D) (D-3*v.h) (v.h+D) f

end Inaba13.Cone
