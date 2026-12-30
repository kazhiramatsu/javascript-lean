import Test262RegExpPastEndArray
import Test262UriBitsArithmetic

/-! The for-loop uses binary64 comparison and postfix increment. Its
inductive execution includes the false exit test as well as each actual
array read, update, exec, message construction and cursor observation. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open Arrays (maxLength)
open Assign (indexKey lengthKey)

def suitable (s : Text) (v : Number) := visible v && decide (s.length < toLength (truncate v))

def Condition (ns : List Number) (i : Nat) (b : Bool) :=
  Reads ns lengthKey (.ofNat ns.length) ∧
    (Number.ofNat i).lt (.ofNat ns.length) = b

inductive Steps (d : Diagnostics) (ns : List Number) : Nat → List Number → World → World → Prop where
  | stop : Condition ns i false → Steps d ns i [] h h
  | more : Condition ns i true →
      Reads ns (indexKey i) v →
      Cycle d.subject v h u →
      Printed d v msg →
      Compound.ArithmeticNumber.run (.ofNat i) (.ofNat 1) .add = some (.ofNat (i+1)) →
      Steps d ns (i+1) vs u t → Steps d ns i (v :: vs) h t

theorem successor {ns : List Number} (eq : ns.drop i = v :: vs) :
    ns.drop (i+1) = vs := by
  induction i generalizing ns with
  | zero =>
    rw [List.drop_zero] at eq
    cases eq;rfl
  | succ i ih =>
    cases ns with
    | nil => cases eq
    | cons x xs => exact ih eq

theorem steps {ns rest : List Number} {d : Diagnostics} (small : ns.length ≤ maxLength)
    (valid : Safe d) (ok : rest.all (suitable d.subject) = true)
    (start : ns.drop i = rest) (idx : i + rest.length = ns.length) :
    Steps d ns i rest (world ns) (world ns) := by
  have fit : ns.length ≤ 2^53 := Nat.le_trans small (by decide)
  induction rest generalizing i with
  | nil =>
    change i = ns.length at idx
    subst i
    have no : ¬ns.length < ns.length := Nat.lt_irrefl _
    exact .stop ⟨extent ns,(Number.natural_lt fit fit).trans (decide_eq_false no)⟩
  | cons v vs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨shown,past⟩ := Bool.and_eq_true_iff.mp first
    have next : i + 1 + vs.length = ns.length := by
      rw [Nat.add_right_comm]
      exact idx
    have below : i < ns.length := by
      rw [← next]
      exact Nat.le_add_right _ _
    have enough : i+1 ≤ 2^53 := Nat.le_trans below fit
    have before : i ≤ 2^53 := Nat.le_trans (Nat.le_succ _) enough
    obtain ⟨msg,format⟩ := printed valid shown
    exact .more ⟨extent ns,(Number.natural_lt before fit).trans (decide_eq_true below)⟩
      (entry small below start)
      (cycle [table ns] (valid.subject.fits (by decide)) (of_decide_eq_true past))
      format (UriBits.add enough) (ih more (successor start) next)

end JsProof.Test262.RegExpPastEnd
