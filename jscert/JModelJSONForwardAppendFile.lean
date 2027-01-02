import JModelJSONSeries
import JModelJSONSourceRun
import Test262JSONForwardAppend

/-!
Append callbacks retain their per-visit stringify, mutation and
reread obligations. The post-call private log is exact. Only its
object graph carries to the following query.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONForwardAppendFile
open Test262 JSONForwardAppend
open GeneratorMeta (Store)

def Run (q : JSONForwardAppend.Query) (live next : Store) :=
  ∃ root h f v s,
    JSONSourceRun.Run live q.source root h f (world q h) [] (.normal v,s) ∧
    Observations q h ∧ next.nodes = s.nodes ∧ s.extra = q.expected

theorem run {q h t} : Run q h t ↔ Ran q h t :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => JSONSourceRun.run

theorem sequence {h xs} : JSONSeries.Covered Run h xs ↔ Sequence h xs := by
  apply JSONSeries.bridge run (fun _ => .nil) Sequence.cons
  intro h q tail ok
  cases ok with
  | cons one rest => exact ⟨_,one,rest⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONForwardAppend.Pass strict src ↔ Accepted sys s JSONForwardAppend.lexAll JSONForwardAppend.parse strict src (JSONSeries.Covered Run ModuleJSON.Data.initial) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,sequence.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,sequence.mp d⟩⟩

end JsProof.JSCert.Registered.JSONForwardAppendFile
