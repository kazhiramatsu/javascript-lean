import Test262AggregateIterPublish

/-!
Use the existing error message conversion and cause phases, then the heap-backed iterator. Assert all three intermediate prefixes and the final order demanded by promiseHelper.js.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def convertHeap (act : Actions) :=
  push (mark (started (.order act)) .convert) act.first
def withMessage (act : Actions) :=
  (convertHeap act).setNode firstId (ErrorRender.make proto (some act.string))
def withIterator (act : Actions) := (openIterator (.order act) (withMessage act)).2
def concluded (act : Actions) := (advance (.order act) (withIterator act)).2

theorem first_action (act : Actions) (good : Strings.allowed act.string = true) :
    ErrorAbrupt.initMessage (ops (.order act)) (started (.order act)) firstId (.object sender) =
      some (.normal (),withMessage act) ∧
    (withMessage act).extra.values = [act.first] := by
  have cast : Strings.toText (ops (.order act)) (started (.order act)) (.object sender) =
      some (.normal act.string,convertHeap act) := by
    refine Strings.coerce_iff.mpr (.value (x:=text act.string) (Conversion.Exotic.run_iff.mp rfl) ?_)
    change (if Strings.allowed act.string then some (Objects.Completion.normal act.string) else none) = _
    rw [good];rfl
  refine ⟨?_,rfl⟩
  rw [ErrorAbrupt.initMessage,ite_eq_right (show Objects.Value.object sender ≠ .undef by intro eq;cases eq),cast]
  rfl

def orderedOps (act : Actions) := Iteration.operations (hooks (.order act)) true root symbol
theorem following (act : Actions) :
    Spread.acquire (orderedOps act) (withMessage act) = .ready stream (withIterator act) ∧
    (withIterator act).extra.values = [act.first,act.second] ∧
    Spread.stepValue (orderedOps act) stream (withIterator act) = .stop .exhausted (concluded act) ∧
    (concluded act).extra.values = [act.first,act.second,act.third] :=
  ⟨rfl,rfl,rfl,rfl⟩

structure InOrder (act : Actions) (t : Store) : Prop where
  good : Strings.allowed act.string = true
  start : (withMessage act).extra.values = [act.first]
  open_ : (withIterator act).extra.values = [act.first,act.second]
  done : run (.order act) 1 = some (.normal (.object firstId),t)
  saved : Saved (concluded act) t []
  entered : t.extra.calls = [.convert,.iterator,.next]
  pushed : t.extra.values = [act.first,act.second,act.third]
  supported : t.extra.unsupported = false

theorem order (act : Actions) (good : Strings.allowed act.string = true) :
    ∃ t, InOrder act t := by
  obtain ⟨msg,first⟩ := first_action act good
  obtain ⟨begin,second,stop,last⟩ := following act
  have node : (concluded act).node firstId = some (ErrorRender.make proto (some act.string)) := rfl
  obtain ⟨t,saved⟩ := save (items:=[]) (Nat.zero_le _) node
  have visit : Spread.Expands (orderedOps act) (withMessage act)
      ⟨.exhausted,concluded act,[]⟩ := .ready begin (.stop stop)
  refine ⟨t,good,first,second,?_,saved,?_,?_,?_⟩
  · refine run_iff.mpr (.normal msg (.normal (ErrorCause.install_iff.mp rfl) ?_))
    exact Assign.bind_some_iff.mpr ⟨_,visit.run (fuel:=1) (Nat.lt_succ_self 0),finish_iff.mpr saved.made⟩
  · rw [saved.same];rfl
  · rw [saved.same];exact last
  · rw [saved.same];rfl

def orderOk (act : Actions) (n : Nat) :=
  Strings.allowed act.string && decide (3 = n ∧ [act.first,act.second,act.third] = [1,2,3])

def Ordered (act : Actions) (n : Nat) :=
  ∃ t, InOrder act t ∧ t.extra.values.length = n ∧ t.extra.values = logged 0 t.extra.values.length

theorem order_iff : orderOk act n = true ↔ Ordered act n := by
  rw [orderOk,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨good,len,entries⟩
    obtain ⟨t,done⟩ := order act good
    refine ⟨t,done,?_,?_⟩
    · rw [done.pushed];exact len
    · rw [done.pushed];exact entries
  · rintro ⟨t,done,len,entries⟩
    rw [done.pushed] at len entries
    exact ⟨done.good,len,entries⟩

end JsProof.Test262.AggregateIter
