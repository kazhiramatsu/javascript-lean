import Test262StringMatchGroupsRoute

/-! Non-global @@match returns the very object produced by exec.
No second run of the pattern is used to explain the observed keys. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringMatchGroups
open Objects
open Values (Text)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpTrack (Instance flags)
open RegExpGroupView (extra)
open StringMatchIterator (builtinExec)
open Strings.Composition (text)

open Strings.Composition (as_text)

theorem no_global (d : Bool) (i : ObjectId) (s : Text) :
    (Objects.RegExpMatches.request i s (flags d)).global = false := by
  cases d <;> rfl

theorem valid_flags (d : Bool) : Text.Representable (flags d) := by
  apply Strings.allowed_iff.mp
  cases d <;> rfl

theorem dynamic {x : Instance} {d : Bool} {s : Text}
    (exec : RegExpExec.Read (ops d x).exec b x.receiver RegExpExec.execKey
      (.normal (.object builtinExec),u))
    (ran : RegExpTrack.Invoked (extra d) x u s result t) :
    RegExpExec.Executes (ops d x).exec b x.receiver s (.normal result,t) := by
  refine Outcome.Follows.normal exec (RegExpExec.dispatch_iff.mp ?_)
  change RegExpExec.dispatch (RegExpTrack.methods (extra d) x) x.receiver s
    (.object builtinExec) u = _
  rw [RegExpTrack.methods,RegExpDynamic.direct,RegExpDynamic.builtin,x.branded]
  exact (RegExpTracks.run_iff _).mpr ran.executed

theorem matched {x : Instance} {d : Bool} {s : Text}
    (path : Route d x h s a u)
    (ran : RegExpTrack.Invoked (extra d) x u s result t) :
    Objects.RegExpMatches.Executed (ops d x) a (.object x.receiver) (text s)
      (.normal (RegExpUnit.external result),t) := by
  obtain ⟨b,flagsRead,exec⟩ := path.steps
  refine Outcome.Follows.normal (Strings.coerce_iff.mp (as_text ran.valid _ _))
    (.normal flagsRead (.normal (Strings.coerce_iff.mp (as_text (valid_flags d) _ _)) ?_))
  dsimp only [Objects.RegExpMatches.Chosen]
  rw [no_global,ite_eq_right (by decide)]
  exact Outcome.Follows.normal (dynamic exec ran) rfl

theorem same_identity {x : Instance} {d : Bool} {s : Text}
    (path : Route d x h s a u)
    (ran : RegExpTrack.Invoked (extra d) x u s (some i) t) :
    Objects.RegExpMatches.run (ops d x) a (.object x.receiver) (text s) =
      some (.normal (.object i),t) :=
  Objects.RegExpMatches.run_iff.mpr (matched path ran)

end JsProof.Test262.StringMatchGroups
