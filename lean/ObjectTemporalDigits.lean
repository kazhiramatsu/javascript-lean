import ObjectTemporalParse
import ObjectTemporalISO

/-!
Read decimal fields as integers. A fractional second is a sequence of
one to nine digits, right-padded to nanoseconds. A leap second belongs
to TimeSecond but never to a numeric UTC offset.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

abbrev Reader (α : Type) := Text → Option (α × Text)

def digits : Nat → Nat → Reader Nat
  | 0,acc,xs => some (acc,xs)
  | _+1,_,[] => none
  | n+1,acc,u::us =>
    if decimal u then digits n (10*acc+(u-48)) us else none

inductive Digits : Nat → Nat → Text → Nat → Text → Prop where
  | stop {a xs} : Digits 0 a xs a xs
  | step {u n a us v t} : 48 ≤ u ∧ u ≤ 57 →
      Digits n (10*a+(u-48)) us v t → Digits (n+1) a (u::us) v t

theorem digits_iff {n a xs v t} :
    digits n a xs = some (v,t) ↔ Digits n a xs v t := by
  constructor
  · induction n generalizing a xs with
    | zero =>
      intro hit
      rw [digits] at hit
      cases hit
      exact .stop
    | succ n ih =>
      cases xs with
      | nil => intro hit; cases hit
      | cons u us =>
        rw [digits,decimal]
        intro hit
        split at hit
        · next h => exact .step (of_decide_eq_true h) (ih hit)
        · cases hit
  · intro proof
    induction proof with
    | stop => rfl
    | step good _ ih => rw [digits,decimal,ite_eq_left (decide_eq_true good)]; exact ih

theorem Digits.cut {n a xs v t} (proof : Digits n a xs v t) : xs.length = n + t.length := by
  induction proof with
  | stop => rw [Nat.zero_add]
  | step _ _ ih => rw [List.length_cons,ih,Nat.succ_add]

def two : Reader Nat := digits 2 0

def fractionDigits : Nat → Nat → Reader Nat
  | 0,acc,rest => some (acc,rest)
  | n+1,acc,[] => some (acc*10^(n+1),[])
  | n+1,acc,u::us =>
    if decimal u then fractionDigits n (acc*10+(u-48)) us
    else some (acc*10^(n+1),u::us)

def fraction : Reader Nat
  | 46::us | 44::us => do
    let (first,t) ← digits 1 0 us
    let (ns,t) ← fractionDigits 8 first t
    guard (!t.head?.any decimal)
    return (ns,t)
  | xs => some (0,xs)

/-- Divide into the three visible fields without decimal or floating
    point rounding. -/
def timeOf (h m s ns : Nat) : Time :=
  ⟨h,m,s,ns/1000000,ns/1000%1000,ns%1000⟩

def second (leap : Bool) (h m : Nat) (xs : Text) : Option (Time × Text) := do
  let (s,t) ← two xs
  guard (s < 60 ∨ (leap = true ∧ s = 60))
  let (ns,t) ← fraction t
  return (timeOf h m (min 59 s) ns,t)

def minute (leap colon : Bool) (h : Nat) (xs : Text) : Option (Time × Text) := do
  let (m,t) ← two xs
  if colon then
    if let 58::more := t then return ← second leap h m more
  else
    if t.head?.any decimal then return ← second leap h m t
  return ({hour := h,minute := m},t)

def clock (leap : Bool) (xs : Text) : Option (Time × Text) := do
  let (h,t) ← two xs
  let (time,t) ← match t with
    | 58::rest => minute leap true h rest
    | _ => if t.head?.any decimal then minute leap false h t else some ({hour := h},t)
  guard time.valid
  return (time,t)

inductive Offset where
  | absent
  | utc
  | numeric (ns : Int)
  deriving Repr, DecidableEq, Lean.ToExpr

def sign : Reader Bool
  | 43::xs => some (false,xs)
  | 45::xs => some (true,xs)
  | _ => none

def numericOffset (xs : Text) : Option Int := do
  let (neg,t) ← sign xs
  let (v,[]) ← clock false t | none
  return if neg then -(v.ns : Int) else v.ns

def offset : Text → Option Offset
  | [] => some .absent
  | [90] | [122] => some .utc
  | xs => (numericOffset xs).map Offset.numeric

theorem ten_digits (a b c d e f g h i j : Nat) (tail : Text)
    (all : [a,b,c,d,e,f,g,h,i,j].all decimal = true) :
    fraction (46::a::b::c::d::e::f::g::h::i::j::tail) = none := by
  simp only [List.all_cons,Bool.and_eq_true] at all
  obtain ⟨a',b',c',d',e',f',g',h',i',j',_⟩ := all
  simp only [fraction,digits,fractionDigits,a',b',c',d',e',f',g',h',i',j',ite_true,
    bind,Option.bind,List.head?,Option.any,guard,Bool.not_true,
    Bool.false_eq_true,ite_false]
  rfl

end JsProof.Objects.Temporal.ISO
