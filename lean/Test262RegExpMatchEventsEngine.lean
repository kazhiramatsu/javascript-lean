import Test262RegExpMatchEventsOpening

/-! Relate the split execution to the full method. A returned object
from the global path is necessarily the collector allocation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open RegExpMatchLens (Step)

theorem executed (start : Opened p s h x t) (ok : resume p s x t = some out) :
    RegExpMatchLens.Executed (response p s) (library p s)
      h (.object s.receiver) (text s.subject) out := by
  obtain ⟨_,_,_,_,_,_,_,subject,flags,result,entry⟩ := start
  rw [← recovers entry] at ok
  exact Outcome.Follows.normal (Strings.coerce_iff.mp subject) <|
    Outcome.Follows.normal (RegExpFlags.access_iff.mp flags) <|
      Outcome.Follows.normal (Strings.coerce_iff.mp result) (RegExpMatchLens.choose_iff.mp ok)

theorem returned (step : Step reader ops' q a x (.exit (.normal (.object i))) y) :
    a = i ∧ 0 < y.count := by
  obtain ⟨⟨c,u⟩,_,eq⟩ := step
  cases c with
  | throwValue | typeError => cases eq
  | normal v =>
    cases v with
    | some => cases eq
    | none =>
      rw [RegExpMatches.classify] at eq
      split at eq
      next => cases eq
      next ne =>
        cases eq
        exact ⟨rfl,Nat.pos_of_ne_zero ne⟩

theorem accumulator (done : PostTest.Within (Step reader ops' q a)
    m x (.normal (.object i)) y) : a = i ∧ 0 < y.count := by
  induction m generalizing x with
  | zero => cases done
  | succ m ih =>
    cases done with
    | stop last => exact returned last
    | next _ rest => exact ih rest

theorem global_array (ok : resume p s ⟨subject,fs,some i⟩ h =
    some (.normal (.object j),t)) : i = j := by
  obtain ⟨⟨out,y⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact (accumulator (RegExpMatchLens.ran_iff.mp ran)).1

theorem direct (ok : RegExpExec.Executes (executor p s) h s.receiver subject
    (.normal (some j),t)) :
    resume p s ⟨subject,fs,none⟩ h = some (.normal (.object j),t) := by
  rw [resume,RegExpUnit.expose,Outcome.after,RegExpExec.run_iff.mpr ok]
  rfl

end JsProof.Test262.RegExpMatchEvents
