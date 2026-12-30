import Test262IntlLegacyMatch
import ObjectIntlLegacySetter

/-!
Transport the getter-read observations of the exact Script proof to
all alternative setter choices, preserving the initial snapshot and the
checks performed after each successful constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacySetter
open Values Objects


open Objects.Intl.LegacyMatch
open Objects.RegExpLegacyAccess (World Convert)
open JsProof.Test262.IntlLegacyMatch
variable {S : Type}

inductive Observed (w : Setter.Overrides) (cast : Convert S) :
    World S → List Setup → World S → Prop where
  | done : Observed w cast h [] h
  | step : Reset (Setter.alter w h) (Setter.alter w k) →
    Made a k → Equal (Setter.alter w (finish a k)) cast labels →
    Observed w cast (finish a k) xs t → Observed w cast h (a::xs) t

theorem reset_reads {h k : World S} (ok : Reset h k) (w : Setter.Overrides) :
    Reset (Setter.alter w h) (Setter.alter w k) := by
  exact ⟨ok.selected,congrArg (fun nodes => nodes.set 0 (Setter.owner w)) ok.nodes,
    ok.retained,ok.updated⟩

theorem compared {h t : World S} {cast : Convert S} {xs}
    (ok : Completed cast h xs t) (w : Setter.Overrides) : Observed w cast h xs t := by
  induction ok with
  | ended => exact .done
  | once changed action _ _ ih =>
    exact .step (reset_reads changed w) action (Setter.matched action.retained.toReady w cast _) ih

def Unchanged (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p ∧
    ∀ {T : Type} (s : T) slots (cast : Convert T) (w : Setter.Overrides),
      Reset (Setter.alter w (prior s slots)) (Setter.alter w (entry s {})) ∧
      Saved cast (Setter.alter w (entry s {})) labels (Setter.alter w (initial s)) ∧
      Observed w cast (initial s) p.calls (done (initial s) p.calls)

theorem transport {strict effective} (checked : Pass strict effective) :
    Unchanged strict effective := by
  obtain ⟨ts,p,input,reader,ok⟩ := checked
  refine ⟨ts,p,input,reader,ok,?_⟩
  intro T s slots cast w
  obtain ⟨cleared,_,steps⟩ := ok.execute s slots cast
  exact ⟨reset_reads cleared w,Setter.savedAll w s cast,compared steps w⟩

end JsProof.Test262.IntlLegacySetter
