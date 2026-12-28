import Test262RegExpGroupViewRealm
import Test262RegExpArrayCheck
import ObjectEnumerateOrdinary

/-! The expected operands in this grammar are dense primitive array
literals. The pinned compareArray helper reads expected before actual,
tests their lengths and compares elements using SameValue. Its loop
bound is the actual length and both operands are ordinary arrays. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroupView
open Objects
open Values (Datum Text)
open StringScripts (World State)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpExecArguments (read Saw)
open RegExpSteps (ops)
open Assign (lengthKey)

def factory : Arrays.Factory State := ⟨some ops.arrayPrototype,fun _ st => st⟩

def elements (xs : List Datum) := xs.map Objects.Value.primitive

def checkArray (h : World) (actual : ObjectId) (expected : List Datum) : Option World := do
  let (i,t) ← Enumerate.create factory h (elements expected)
  let pair : Pair := ⟨i,actual⟩
  if expected.length ≤ Arrays.maxLength && compare t pair lengthKey &&
      read t actual lengthKey (.number (.ofNat expected.length)) &&
      loop t pair 0 expected.length then
    return t
  none

structure ComparedTo (h : World) (actual : ObjectId) (expected : List Datum) (t : World) : Prop where
  arrays : ∃ i, Enumerate.Created factory h (elements expected) i t ∧
    Compared t ⟨i,actual⟩ lengthKey ∧
    Saw t actual lengthKey (.number (.ofNat expected.length)) ∧
    Iterated t ⟨i,actual⟩ expected.length 0

theorem compared (ok : checkArray h actual expected = some t) :
    ComparedTo h actual expected t := by
  obtain ⟨⟨i,u⟩,built,done⟩ := Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next yes =>
    cases done
    obtain ⟨pre,each⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨a,size⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨small,both⟩ := Bool.and_eq_true_iff.mp a
    have count := RegExpExecArguments.saw size
    exact ⟨i,Enumerate.created built,RegExpArray.compared both,count,
      RegExpArray.iterated (of_decide_eq_true small) count (Nat.zero_add _) each⟩
  next => cases done

def range (a b : Nat) := [Datum.number (.ofNat a),Datum.number (.ofNat b)]

end JsProof.Test262.RegExpGroupView
