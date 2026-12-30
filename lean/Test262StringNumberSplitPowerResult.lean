import Test262StringNumberSplitPowerBuild
import Test262RegExpArrayCheck

/-! Observe the result through a fresh literal of expected strings.
Use actual constructor and length reads. An indexed loop compares the
two arrays with SameValue at every index, including a final failed
Number guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringNumberSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

open StringSplitPower (Power)

open RegExpArray (Pair compare Compared compared loop Iterated iterated)
open RegExpExecArguments (read saw Saw)

def items (h : World) (pair : Pair) (n : Nat) : Inspection → Bool
  | .item => compare h pair (Assign.indexKey 0)
  | .all => decide (n ≤ Arrays.maxLength) &&
      read h pair.expected Assign.lengthKey (.number (.ofNat n)) &&
      loop h pair 0 n

def Items (h : World) (pair : Pair) (n : Nat) : Inspection → Prop
  | .item => Compared h pair (Assign.indexKey 0)
  | .all => Iterated h pair n 0

theorem items_ok (ok : items h pair n inspect = true) : Items h pair n inspect := by
  cases inspect with
  | item => exact compared ok
  | all =>
    rw [items,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact iterated (of_decide_eq_true ok.1.1) (saw ok.1.2) (Nat.zero_add _) ok.2

def reads (i : ObjectId) : List RegExpMatch.Lookup :=
  [⟨i,key "constructor",arrayFn⟩,⟨root,key "Array",arrayFn⟩]

def observe (h : World) (p : Program) (xs : List Text) : Option World := do
  let (i,t) ← StringSplit.create h xs
  let (j,u) ← StringSplit.create t p.expected
  let pair := Pair.mk i j
  guard (decide (i ≠ j) && RegExpMatch.resolve u (reads i) &&
    compare u pair Assign.lengthKey && items u pair p.expected.length p.inspect)
  return u

def Observed (h : World) (p : Program) (xs : List Text) (v : World) :=
  ∃ i t j, StringSplit.Created h xs i t ∧ StringSplit.Created t p.expected j v ∧
    i ≠ j ∧ RegExpMatch.Resolved v (reads i) ∧ Compared v ⟨i,j⟩ Assign.lengthKey ∧
    Items v ⟨i,j⟩ p.expected.length p.inspect

theorem observed (ok : observe h p xs = some v) : Observed h p xs v := by
  obtain ⟨⟨i,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have checks := GeneratorMeta.guarded test
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨diff,lookup⟩,size⟩,values⟩ := checks
  exact ⟨i,t,j,StringSplit.created first,StringSplit.created second,of_decide_eq_true diff,
    RegExpMatch.resolved lookup,compared size,items_ok values⟩

end JsProof.Test262.StringNumberSplitPower
