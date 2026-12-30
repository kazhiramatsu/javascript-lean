import Test262DateDefaultRowsAdd

/-! Prove the same result over every permitted zone string. Only numeric cases and digit conversion are evaluated on concrete numbers. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateDefaultRows
open Objects Objects.Dates
open Values (Number Datum Text)
open GeneratorMeta (V key num ascii)
open DatePeerCopy (Origin initial)
open Conversion (toStringKey valueOfKey)
open Conversion.Exotic (argument Converts)

def DynamicSum (h : Frame) (o : Origin) (c : Change) (r : Option Nat) (e : Sum) :=
  ∃ a b, Added h o c r a ∧ Expected h.toHost e b ∧ Harness.Returns (some true) a b

def numericOK (l : Nat) (r : Option Nat) (e : Sum) : Bool :=
  match plus l (r.getD l),e.numeric with
  | some a,some b => Harness.accepts (some true) a b
  | _,_ => false

theorem numericSum {l r e} (ok : numericOK l r e = true)
    (h : Frame) (o : Origin) : DynamicSum h o (.string (.natural l)) r e := by
  unfold numericOK at ok
  cases x : plus l (r.getD l) <;> rw [x] at ok <;> try cases ok
  cases y : e.numeric <;> rw [y] at ok <;> try cases ok
  refine ⟨_,_,added_order _ _ _ ?_,expected y h.toHost,(Harness.accepts_iff _ _ _).mp ok⟩
  cases r <;> exact computed x

def textOK : Option Nat → Sum → Bool
  | none,.pair => true
  | some n,.suffix s => suffixMatches n s
  | _,_ => false

theorem textSum {r e} (ok : textOK r e = true)
    (h : Frame) (o : Origin) (c : Change) (v : c.output h.toHost = .text h.ds) :
    DynamicSum h o c r e := by
  cases r <;> cases e <;> try cases ok
  · refine ⟨_,_,added_order _ _ _ ?_,.pair (enough h.toHost).1 Compound.add_text,same _⟩
    rw [v]
    exact Compound.add_text
  · obtain ⟨enough,actual⟩ := with_digit ok h.toHost
    refine ⟨_,_,added_order _ _ _ ?_,.suffix enough Compound.add_text,same _⟩
    rw [v]
    exact actual

def addition : Change → Option Nat → Sum → Bool
  | .string (.natural l),r,e => numericOK l r e
  | .string (.text _),_,_ => false
  | _,r,e => textOK r e

theorem addition_ok {c r e} (ok : addition c r e = true)
    (h : Frame) (o : Origin) : DynamicSum h o c r e := by
  cases c with
  | none => exact textSum ok h o .none rfl
  | value d => exact textSum ok h o (.value d) rfl
  | string s =>
    cases s with
    | text => cases ok
    | natural => exact numericSum ok h o

def other (h : Host) : Option Nat → V
  | none => h.text
  | some n => num n

def loose : Change → Option Nat → Bool → Bool
  | .none,none,b | .value _,none,b => b
  | .string (.natural n),some v,b => decide (ObjectBox.primitiveEqual (num n) (num v) = some b)
  | _,_,_ => false

def Equal (h : Frame) (o : Origin) (c : Change) (r : Option Nat) (b : Bool) :=
  Converts (ops h o c) 0 (area h o c) none self (.normal (.primitive (c.output h.toHost)),area h o c)
    ∧ ∃ q, ObjectBox.primitiveEqual (.primitive (c.output h.toHost)) (other h.toHost r) = some q ∧
      Harness.Returns (some true) (.flag q) (.flag b)

theorem same_display (h : Host) : ObjectBox.primitiveEqual h.text h.text = some true := by
  change some (decide (h.text = h.text)) = some true
  rw [decide_eq_true (Eq.refl _)]

theorem loose_ok {c r b} (ok : loose c r b = true)
    (h : Frame) (o : Origin) : Equal h o c r b := by
  refine ⟨converted h o c,b,?_,same _⟩
  cases c with
  | none | value =>
    cases r with
    | none => change b = true at ok; rw [ok]; exact same_display _
    | some => cases ok
  | string s =>
    cases s <;> cases r <;> try cases ok
    exact of_decide_eq_true ok

end JsProof.Test262.DateDefaultRows
