import JModelJSONSeries
import Test262JSONVisibility

/-!
Reset the callback log on every visit, retain the whole object graph
between calls, and require each proxy to have been installed on the
actual receiver before its return history can be inspected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONVisibilityFile
open Test262 JSONVisibility
open Values (Text)
open GeneratorMeta (Store)

def Run (field : Text) (q : JSONVisibility.Step) (live next : Store) :=
  ∃ v input s, JSONShift.Validated q.input ∧ JSONReadRun.Actual live q.input v input ∧
    JSONRevive.Both (world q input) 64 0 (JSONReviver.initial input {}) v (.normal v,s) ∧
    present field s = true ∧ attached q s v = true ∧
    (q.expected = true ↔ ∃ i, (i,field) ∈ s.extra.returns) ∧ next.nodes = s.nodes

theorem run_iff {field q h t} : Run field q h t ↔ Ran field q h t :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr JSONShift.validated (and_congr JSONReadRun.actual (and_congr JSONRevive.both .rfl))

theorem sequence {field h xs} :
    JSONSeries.Covered (Run field) h xs ↔ Sequence field h xs := by
  apply JSONSeries.bridge run_iff (fun _ => .nil) Sequence.cons
  intro h q tail ok
  cases ok with
  | cons one rest => exact ⟨_,one,rest⟩

def Evidence (p : JSONVisibility.Program) :=
  ∃ live, Ready p live ∧ JSONSeries.Covered (Run p.field) live p.steps

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  exists_congr fun _ => and_congr .rfl sequence

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONVisibility.Pass strict src ↔ Accepted sys s JSONVisibility.lexAll JSONVisibility.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONVisibilityFile
