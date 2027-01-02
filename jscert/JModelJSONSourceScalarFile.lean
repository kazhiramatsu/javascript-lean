import JModelJSONReadRun
import Test262JSONSourceScalar

/-!
Scalar source slices exclude outer whitespace. The root return is
verified for every child record table, with exactly one wrapper added
and the source counter incremented once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSourceScalarFile
open Test262 JSONSourceScalar Objects
open JSONContext (Sources wanted world)
open ModuleJSON.Data (initial)
open AsyncMachine (Ends)
open IsolatedRead (demand)

def Returned (sources : Sources) (node : JSONSlice.Node) :=
  ∀ table, JSONEffect.Emit (JSONRevive.start (world sources initial) 64
    (.es2026 table (some node.record)) 0 node.value) initialHeap
    (.normal node.value,⟨initial.nodes ++ [Reviver.root 0 node.value],1⟩)

theorem returned {sources node} :
    Returned sources node ↔ JSONSourceScalar.Returned sources node :=
  forall_congr' fun _ => JSONRevive.run

def Trial (q : JSONSourceScalar.Query) :=
  ∃ node tail d, JSONSlice.Atom q.input node tail ∧ JSONGrammar.trim tail = [] ∧
    JSONParsed.Parsed q.input (.normal node.value initial) ∧
    Ends (demand q.expected.eval) () d () ∧ node.value = .primitive d ∧
    Ends (demand (wanted q.sources 0)) () node.source () ∧ Returned q.sources node ∧
    JSONContext.Checked q.sources initial

theorem trial {q} : Trial q ↔ Correct q := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr .rfl (and_congr .rfl (and_congr JSONParsed.parsed
      (and_congr ?_ (and_congr .rfl (and_congr ?_ (and_congr returned .rfl))))))
  all_goals rw [IsolatedRead.trace,IsolatedRead.asked]

def Evidence (p : JSONSourceScalar.Program) := ∀ q ∈ p, Trial q

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  forall_congr' fun _ => forall_congr' fun _ => trial

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONSourceScalar.Pass strict src ↔ Accepted sys s JSONSourceScalar.lexAll JSONSourceScalar.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONSourceScalarFile
