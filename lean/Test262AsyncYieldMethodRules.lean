import Test262AsyncYieldMethodDispatchRules

/-!
For each accepted delegated-yield script the independent relation
has the complete reaction sequence. Its observed values are exactly
the source expectations, including getter counts and completion flags.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

inductive Reaction (p : Program) (f : Nat) (s : State) (j : Job) : State → Ops → Prop
  | record {t ops} : Dispatch p f s j t ops →
      Reaction p f s j {t with path := s.path ++ [j.1]} ops

theorem reaction_iff {p f s j t ops} : handle p f s j = some (t,ops) ↔ Reaction p f s j t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .record (dispatch_sound step)
  · rintro ⟨step⟩
    rw [handle,dispatch_complete step]
    rfl

def rules (p : Program) : PromiseSpec.Client Task State where
  start := Initial p.form
  react := Reaction p
  accept s := match p.form with
    | .emptyArray => s.reports = [[]] ∧ p.expected = [] ∧ s.compared = none
    | _ => s.reports = [[undef]] ∧ s.compared = some p.expected

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  change accepts p s = true ↔ _
  dsimp only [rules,accepts]
  cases p.form <;> exact decide_eq_true_iff

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ jobs.map Prod.fst = history p.form ∧
    observations p.form = p.expected

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted,_⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    obtain ⟨_,_,e⟩ := ok.execution (implements p)
    obtain ⟨order,_,same,_⟩ := execution e
    exact ⟨ts,p,jobs,lex,parsed,ok,order,same⟩

end JsProof.Test262.AsyncYieldMethod
