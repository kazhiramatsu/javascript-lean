import Test262ThrowValueLaws
import Test262CompoundNumbers
import Test262Assert

/-!
Primitive throw operands. Logical expressions return the selected value. Arithmetic over Numbers shares the compound-operator implementation, including binary64 rounding. String addition appends UTF-16 code units within the language length bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowValue
open JsProof.Values (Datum Number)
open JsProof.Objects.Compound (Binary)
open GeneratorMeta (unpack repack)

inductive Name where
  | a | b | ex | flag
  deriving Lean.ToExpr, DecidableEq

structure Store where
  a : Option Datum := none
  b : Option Datum := none
  ex : Option Datum := none
  flag : Option Datum := none

def Store.get (s : Store) : Name → Option Datum
  | .a => s.a
  | .b => s.b
  | .ex => s.ex
  | .flag => s.flag

def Store.set (s : Store) (name : Name) (v : Datum) :=
  match name with
  | .a => {s with a := some v}
  | .b => {s with b := some v}
  | .ex => {s with ex := some v}
  | .flag => {s with flag := some v}

theorem Store.here (s : Store) (k : Name) (v : Datum) :
    (s.set k v).get k = some v := by cases k <;> rfl

theorem Store.other {k j : Name} (s : Store) (v : Datum) (h : k ≠ j) :
    (s.set k v).get j = s.get j := by
  cases k <;> cases j <;> first | rfl | exact absurd rfl h

inductive Expr where
  | value (v : Datum)
  | read (name : Name)
  | negate (e : Expr)
  | logical (short : Bool) (x y : Expr)
  | choose (test yes no : Expr)
  | binary (op : Binary) (x y : Expr)
  deriving Lean.ToExpr

def compute (op : Binary) : Datum → Datum → Option Datum
  | .number x,.number y => (Compound.ArithmeticNumber.run x y op).map Datum.number
  | .text a,.text b => do
    guard (op = .add)
    guard (a.length + b.length ≤ 9007199254740991)
    pure (.text (a ++ b))
  | _,_ => none

def eval (s : Store) : Expr → Option Datum
  | .value v => some v
  | .read k => s.get k
  | .negate e => do pure (.flag (!(← eval s e).truth))
  | .logical short a b => do
    let v ← eval s a
    if v.truth = short then pure v else eval s b
  | .choose c a b => do
    let v ← eval s c
    if v.truth then eval s a else eval s b
  | .binary op a b => do compute op (← eval s a) (← eval s b)

inductive Evaluated (s : Store) : Expr → Datum → Prop
  | value : Evaluated s (.value v) v
  | read : s.get k = some v → Evaluated s (.read k) v
  | negate : Evaluated s a v → Evaluated s (.negate a) (.flag (!v.truth))
  | skip : Evaluated s a v → v.truth = short → Evaluated s (.logical short a b) v
  | right : Evaluated s a v → v.truth ≠ short → Evaluated s b w →
      Evaluated s (.logical short a b) w
  | yes : Evaluated s c v → v.truth = true → Evaluated s a w →
      Evaluated s (.choose c a b) w
  | no : Evaluated s c v → v.truth = false → Evaluated s b w →
      Evaluated s (.choose c a b) w
  | binary : Evaluated s a v → Evaluated s b w → compute op v w = some t →
      Evaluated s (.binary op a b) t

theorem evaluated {s e x} (h : eval s e = some x) : Evaluated s e x := by
  induction e generalizing x with
  | value => cases h;exact .value
  | read => exact .read h
  | negate a ih =>
    rw [eval] at h
    obtain ⟨v,ok,h⟩ := unpack h
    cases h
    exact .negate (ih ok)
  | logical short a b l r =>
    rw [eval] at h
    obtain ⟨v,ok,h⟩ := unpack h
    by_cases yes : v.truth = short
    · rw [ite_eq_left yes] at h
      cases h
      exact .skip (l ok) yes
    · rw [ite_eq_right yes] at h
      exact .right (l ok) yes (r h)
  | choose c a b cond l r =>
    rw [eval] at h
    obtain ⟨v,ok,h⟩ := unpack h
    cases yes : v.truth with
    | true => rw [yes] at h;exact .yes (cond ok) yes (l h)
    | false => rw [yes] at h;exact .no (cond ok) yes (r h)
  | binary op a b l r =>
    rw [eval] at h
    obtain ⟨v,first,h⟩ := unpack h
    obtain ⟨w,second,computed⟩ := unpack h
    exact .binary (l first) (r second) computed

theorem Evaluated.known (h : Evaluated s e x) : eval s e = some x := by
  induction h with
  | value => rfl
  | read hit => exact hit
  | negate _ arg => rw [eval];exact repack arg rfl
  | skip _ yes arg =>
    rw [eval];refine repack arg ?_
    rw [ite_eq_left yes];rfl
  | right _ no _ lhs rhs =>
    rw [eval];refine repack lhs ?_
    rw [ite_eq_right no];exact rhs
  | yes _ take _ cond arg =>
    rw [eval];refine repack cond ?_
    rw [take];exact arg
  | no _ take _ cond arg =>
    rw [eval];refine repack cond ?_
    rw [take];exact arg
  | binary _ _ result first second =>
    rw [eval];exact repack first (repack second result)

theorem eval_iff : eval s e = some x ↔ Evaluated s e x := ⟨evaluated,Evaluated.known⟩

end JsProof.Test262.ThrowValue
