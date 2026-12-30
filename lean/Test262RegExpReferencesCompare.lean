import Test262RegExpMeasured

/-! compareArray(actual, expected) evaluates argument expressions
left to right. The helper reads expected.length first, then actual.length,
and compares each expected element against the actual element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open Assign (lengthKey)
open RegExpExecArguments (read Saw saw)
open RegExpIterator (globalId)
open RegExpArray (Pair compare Compared loop Iterated)

def initial : World :=
  let base := StringPattern.initial
  let root := ((base.node globalId).getD {}).put (key "undefined") (.data .undef false false false)
  base.setNode globalId root

theorem global_undefined : RegExpIndexView.absentName.Read initial :=
  RegExpMatch.Lookup.read (by decide +kernel)

def agrees (h : World) (expected actual : ObjectId) : Bool :=
  match (h.node actual).bind Arrays.lengthOf with
  | some (n,_) =>
    let pair : Pair := ⟨expected,actual⟩
    n ≤ Arrays.maxLength && compare h pair lengthKey &&
      read h actual lengthKey (.number (.ofNat n)) && loop h pair 0 n
  | none => false

def Agrees (h : World) (expected actual : ObjectId) :=
  ∃ n, Compared h ⟨expected,actual⟩ lengthKey ∧
    Iterated h ⟨expected,actual⟩ n 0

theorem agreement (ok : agrees h expected actual = true) : Agrees h expected actual := by
  unfold agrees at ok
  split at ok
  next n _ _ =>
    obtain ⟨pre,each⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨both,length⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨bounded,size⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨n,RegExpArray.compared size,
      RegExpArray.iterated (of_decide_eq_true bounded) (saw length) (Nat.zero_add n) each⟩
  next => cases ok

/-- When both operands are ordinary records with no length property,
the helper never inspects their keys or values. The first loop guard
compares zero with ToNumber(undefined). -/
def vacuous (h : World) (expected actual : ObjectId) :=
  read h expected lengthKey .undef && read h actual lengthKey .undef

structure Vacuous (h : World) (expected actual : ObjectId) : Prop where
  expectedLength : Saw h expected lengthKey .undef
  actualLength : Saw h actual lengthKey .undef
  same : Harness.same .undef .undef = true
  number : ∀ c : Strings.Codec, c.asNumber .undef = some (.normal .nan)
  firstGuard : Values.Number.posZero.lt .nan = false

theorem vacuity (ok : vacuous h expected actual = true) : Vacuous h expected actual := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨saw left,saw right,rfl,fun _ => rfl,rfl⟩

end JsProof.Test262.RegExpReferences
