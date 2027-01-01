import FlowClassStringPlan

/-! Trace equivalence includes the returned value, ordered effects and
    post-state. Neither a thrown object nor TypeError resumes a pending
    conversion, even if the conversion has changed the heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.StringPlan
open Objects
open Values (Datum Text Number)
open Linear (effect sequence machine emit effect_of_implements)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S A : Type}
variable {m : Methods S} {ops : Strings.Ops S}

def Trace (m : Methods S) (ops : Strings.Ops S) (p : Strings.Plan) (h : Heap S)
    (out : Strings.Trace S) (t : Heap S) :=
  VM.Trace Linear.expansion (VM.start (compile m ops p) h) (VM.start (.done out) t)

theorem run_iff (ok : Models m ops) {h p out t} :
    Runs machine (compile m ops p) h out t ↔ Strings.Executes ops h p out ∧ out.heap = t := by
  rw [Linear.runs_iff,compile_effect ok,← Strings.run_iff]
  cases p.run ops h with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some a =>
    constructor
    · intro hit
      cases hit
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      rfl

theorem trace_iff (ok : Models m ops) {h p out t} :
    Trace m ops p h out t ↔ Strings.Executes ops h p out ∧ out.heap = t :=
  VM.execution_iff.trans (run_iff ok)

theorem events (ok : Models m ops) {h p out t} (seen : Trace m ops p h out t) :
    Strings.Effects ops h out.events out.result t := by
  obtain ⟨ran,rfl⟩ := (trace_iff ok).mp seen
  exact Strings.effects ran

theorem thrown (ok : Models m ops) {h t e} {r : Strings.Request A}
    (abrupt : r.Evaluated ops h (.throwValue e,t)) (k : A → Strings.Plan) :
    Trace m ops (.ask r k) h ⟨.throwValue e,t,[r.record (.throwValue e)]⟩ t :=
  (trace_iff ok).mpr ⟨.thrown abrupt,rfl⟩

theorem rejected (ok : Models m ops) {h t} {r : Strings.Request A}
    (abrupt : r.Evaluated ops h (.typeError,t)) (k : A → Strings.Plan) :
    Trace m ops (.ask r k) h ⟨.typeError,t,[r.record .typeError]⟩ t :=
  (trace_iff ok).mpr ⟨.failed abrupt,rfl⟩

theorem prepend (ok : Models m ops) {h t out u a} {r : Strings.Request A}
    (first : r.Evaluated ops h (.normal a,t)) (k : A → Strings.Plan)
    (tail : Trace m ops (k a) t out u) :
    Trace m ops (.ask r k) h (out.prepend (r.record (.normal a))) u := by
  obtain ⟨second,rfl⟩ := (trace_iff ok).mp tail
  exact (trace_iff ok).mpr ⟨.next first second,rfl⟩

end JsProof.Flow.StringPlan
