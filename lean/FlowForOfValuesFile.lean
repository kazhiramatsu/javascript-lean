import FlowForOfValuesChecks
import Test262ForOfValues

/-!
Flat and nested scripts determine their reports before the observer
runs. The projection recovers the exact number of next calls, terminal
counter update and the original numeric precision bound. The nested
case additionally exposes both outer and inner VM executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfValuesComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final Cursor Client Text)
open ForOf.Sequence (Log incremented finish ready Row afterInner reset)
open ForOfComposition (Actions Models generator generator_model Acts BodyCode Execution)
variable {A : Type} {xs ys : List Scalar}
open ForOf.Sequence (Producer Report Counter Pattern Segments pieces)
open Values.Text (SurrogatePair)
variable {p : Program} {r : Report}

open ForOf.Sequence (Nested ExactNumbers Verified)

theorem checked {strict source} (ok : ForOfComposition.Pass profile strict source) :
    ∃ ts p r, LexedWith ForOf.lexAll strict source ts ∧ ForOf.Sequence.read ts = some p ∧
      Trace (evaluate p) () r () ∧ Trace (observe p r) () () () ∧
      Verified p ∧ ExactNumbers p := by
  obtain ⟨ts,p,lexed,read,ran⟩ := ok
  obtain ⟨r,action,obs⟩ := ForOfComposition.observations.mp ran
  have old := (ForOfComposition.check_iff (d := profile)).mpr ran
  exact ⟨ts,p,r,lexed,read,action,obs,ForOf.Sequence.verified old,
    ForOf.Sequence.arithmetic read old⟩

theorem custom_count {delta limit n : Nat}
    (tr : Trace (profile.script (.flat (.custom delta limit) xs n)) () () ()) :
    xs.length = n ∧ limit = (n+1)*delta ∧
    ∃ out, Execution (custom delta limit) [] (n+1) .undef {} out ∧
      out.state.cursor = limit ∧ out.state.observed = xs := by
  obtain ⟨len,lim,out,steps,final,seen⟩ := ForOf.Sequence.verified
    ((ForOfComposition.check_iff (d := profile)).mpr tr)
  exact ⟨len,lim,out,(ForOfComposition.execution_iff (counter_model ..)).mpr steps,final,seen⟩

theorem nested (xs ys : List Scalar) :
    let rows := xs.map (reset ys)
    Trace (grid xs ys) () rows () ∧ Nested ys xs rows (1 + xs.length * ((ys.length+1)+1)) ∧
    Execution (generator (inner ys)) [] (xs.length+1) .undef ⟨ready false xs,{}⟩
      (finish (reset ys) afterInner {} .undef xs) ∧
    ∀ r ∈ rows, r.inner = some ys ∧
      Execution (generator (log id incremented)) [] (ys.length+1) .undef ⟨ready false ys,{}⟩
        (finish id incremented {} .undef ys) := by
  refine ⟨Query.trace.mpr (generated (inner_acts ys) xs),ForOf.Sequence.nested_exact xs ys,
    (ForOfComposition.execution_iff (generator_model (inner_acts ys))).mpr
      (ForOf.Sequence.visits ..),?_⟩
  intro r mem
  refine ⟨?_,visits ..⟩
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    cases mem with
    | head => exact ForOf.Sequence.ordinary_exact ys
    | tail _ more => exact ih more

end JsProof.Test262.ForOfValuesComposition
