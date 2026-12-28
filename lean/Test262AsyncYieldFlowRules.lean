import Test262AsyncYieldFlowClientRules

/-!
The accepted path contains all observers and the exact delivery
order. In particular a thenable's call must precede its operand
resumption, whereas an already fulfilled promise needs no such job.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldFlow
open Async (Outcome unitResult)

inductive Reaction (f : Nat) (s : Log) (j : Job) : Log → Ops → Prop
  | record {t ops} : Dispatch f s j t ops →
      Reaction f s j {t with path := s.path ++ [mark j]} ops

theorem reaction_iff {f s j t ops} : handle f s j = some (t,ops) ↔ Reaction f s j t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .record (dispatch_iff.mp step)
  · rintro ⟨step⟩
    rw [handle,dispatch_iff.mpr step]
    rfl


def rules (p : Program) : PromiseSpec.Client Task Log where
  start := Initial p
  react := Reaction
  accept s := s.done = [undef] ∧ s.delivered = replies p.body ∧ s.observed = replies p.body ∧
    s.suspended = suspended p.body ∧ s.path = order p.body

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  change accepts p.body s = true ↔ _
  rw [accepts,decide_eq_true_iff]
  rfl

def Interpreted (ctor strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    helper p.body = ctor ∧ PromiseSpec.Conforms (rules p) jobs ∧ jobs.map mark = order p.body

theorem interpreted_iff {ctor strict source} : Interpreted ctor strict source ↔ Pass ctor strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,flag,accepted,_⟩
    exact ⟨ts,p,lex,parsed,flag,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,flag,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    obtain ⟨_,_,e⟩ := ok.execution (implements p)
    exact ⟨ts,p,jobs,lex,parsed,flag,ok,(execution e).1⟩

end JsProof.Test262.AsyncYieldFlow
