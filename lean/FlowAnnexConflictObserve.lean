import FlowAnnexConflictError
import Test262AnnexConflictObservation

/-!
The observer uses the two actual lookup paths on the exposed realm.
The first one must throw an instance with the expected prototype.
The second, typeof, must finish without invoking GetValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexConflictComposition
open Objects Objects.Compound Flow.Linear AnnexConflict
open Values (Text)
open AnnexEval (State V Home Form)
open GeneratorMeta (ascii key)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {site : Site} {form : Form}
   {s t : State} {home : Home} {text : Text} {strict : Bool}


structure Probe (s : State) (text : Text) : Prop where
  getValue : Trace raised (exposed s) () (exposed s)
  errorClass : Trace (isReference 5) (exposed s) true (exposed s)
  typeOf : Trace absent (exposed s) () (exposed s)
  result : text = ascii "undefined"

theorem probe_iff : Probe s text ↔ Pair s text := by
  constructor
  · intro ok
    have missing := absent_iff.mp ok.typeOf
    have unavailable : Missing s := by
      refine ⟨missing,?_,reference_iff.mp ok.errorClass⟩
      unfold TryCatch.read
      dsimp only
      unfold testContext at missing
      rw [missing]
      rfl
    exact (pair_iff unavailable).mpr ok.result
  · intro ok
    have hit := absent_iff.mpr ok.missing.unresolved
    exact ⟨raises hit,reference_iff.mpr ok.missing.reference,hit,(pair_iff ok.missing).mp ok⟩

theorem bound_rejected {r : Env.Record} (found : Env.resolve testContext (exposed s) TryCatch.scopes =
    some (.normal (some r),exposed s)) : ¬ Probe s text := by
  intro ok
  have missing := absent_iff.mp ok.typeOf
  rw [found] at missing
  cases missing

end JsProof.Test262.AnnexConflictComposition
