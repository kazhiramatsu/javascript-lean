import FlowClassStringRecipe

/-! Each event belongs to a single conversion. Its returned heap starts
    the next part of the recipe, including any abrupt suffix. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TextRecipe
open Objects
open Linear (effect sequence machine effect_of_implements)
open StringPlan (Methods Models request request_iff)
open Objects.Strings.Build (Recipe Finish Report Execution)
variable {S A : Type} {m : Methods S} {ops : Strings.Ops S}

def Trace (m : Methods S) (ops : Strings.Ops S) (p : Recipe) (h : Heap S)
    (out : Report S) (t : Heap S) :=
  VM.Trace Linear.expansion (VM.start (compile m ops p) h) (VM.start (.done out) t)

theorem run_iff (ok : Models m ops) {h p out t} :
    Runs machine (compile m ops p) h out t ↔ Execution ops h p out ∧ out.heap = t := by
  rw [Linear.runs_iff,compile_effect ok,← Strings.Build.run_iff]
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
    Trace m ops p h out t ↔ Execution ops h p out ∧ out.heap = t :=
  VM.execution_iff.trans (run_iff ok)

theorem thrown (ok : Models m ops) {h t e} {r : Strings.Request A}
    (abrupt : r.Evaluated ops h (.throwValue e,t)) (k : A → Recipe) :
    Trace m ops (.ask r k) h ⟨.throwValue e,t,[r.record (.throwValue e)]⟩ t :=
  (trace_iff ok).mpr ⟨.thrown abrupt,rfl⟩

theorem rejected (ok : Models m ops) {h t} {r : Strings.Request A}
    (abrupt : r.Evaluated ops h (.typeError,t)) (k : A → Recipe) :
    Trace m ops (.ask r k) h ⟨.typeError,t,[r.record .typeError]⟩ t :=
  (trace_iff ok).mpr ⟨.failed abrupt,rfl⟩

theorem prepend (ok : Models m ops) {h t out u a} {r : Strings.Request A}
    (first : r.Evaluated ops h (.normal a,t)) (k : A → Recipe)
    (tail : Trace m ops (k a) t out u) :
    Trace m ops (.ask r k) h (out.prepend (r.record (.normal a))) u := by
  obtain ⟨second,rfl⟩ := (trace_iff ok).mp tail
  exact (trace_iff ok).mpr ⟨.next first second,rfl⟩

end JsProof.Flow.TextRecipe
