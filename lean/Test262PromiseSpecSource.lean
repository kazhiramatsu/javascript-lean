import Test262PromiseSpecTheorems
import Test262Source

/-!
A second, separately audited source theorem for clients of the common native queue. It preserves the full input and gives an exact budget for the observed FIFO.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

variable {T P : Type} {lex : String → Result T} {parse : T → Option P}
  {strict : Bool} {src : String} {drive : P → Driver K D}

/-- A source, parser and driver determine the client. This guarantee
refines only Promise commands and reaction delivery. It keeps callback
implementations explicit and does not turn them into language rules. -/
def Source (lex : String → Result T) (parse : T → Option P)
    (drive : P → Driver K D) (strict : Bool) (src : String) :=
  ∃ ts p jobs, LexedWith lex strict src ts ∧ parse ts = some p ∧
    Conforms (callbacks (drive p)) jobs

theorem source_iff :
    Source lex parse drive strict src ↔
      ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ (drive p).Passes := by
  constructor
  · rintro ⟨ts,p,jobs,tokens,read,ok⟩
    exact ⟨ts,p,tokens,read,(passes_iff (opaque_client _)).mpr ⟨jobs,ok⟩⟩
  · rintro ⟨ts,p,tokens,read,ok⟩
    obtain ⟨jobs,ev⟩ := (passes_iff (opaque_client _)).mp ok
    exact ⟨ts,p,jobs,tokens,read,ev⟩

theorem Source.delivered (h : Source lex parse drive strict src) :
    ∃ ts p jobs z m, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Evaluate (callbacks (drive p)) jobs z m ∧ m.queue = [] ∧ (drive p).accept z = true ∧
      (∀ i, ¬ m.tracked i) ∧ (∀ fuel, (drive p).check fuel = true ↔ jobs.length ≤ fuel) := by
  obtain ⟨ts,p,jobs,tokens,read,z,m,ev,accepted,clean⟩ := h
  refine ⟨ts,p,jobs,z,m,tokens,read,ev,ev.final.2,accepted,clean,?_⟩
  intro fuel
  rw [check_iff (opaque_client _)]
  constructor
  · rintro ⟨_,⟨_,_,ev',_,_⟩,le⟩
    rw [(deterministic (opaque_client _) ev ev').1]
    exact le
  · intro le
    exact ⟨_,⟨_,_,ev,accepted,clean⟩,le⟩

end JsProof.Test262.PromiseSpec
