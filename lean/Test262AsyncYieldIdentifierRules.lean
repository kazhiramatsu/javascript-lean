import Test262AsyncYieldIdentifierRequestRules

/-!
Observation requires the iterator result for this exact slot.
Unlike the simple observer, the final observer also has a reaction
that forwards either fulfillment or rejection to the harness.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldIdentifier
open Async (Outcome unitResult)

inductive Dispatch (f : Nat) (s : State) : Job → State → Ops → Prop
  | resume {i v t ops} : Resume f s i v t ops → Dispatch f s (.resume i,.fulfilled v) t ops
  | pass {i d q} : inspect s.here s.emitted i q = true →
      Dispatch f s (.observe i d q,.fulfilled (packet i))
        {s with accepted := s.accepted ++ [i]} [.settle d (.fulfilled undef)]
  | fail {i d q} : inspect s.here s.emitted i q = false →
      Dispatch f s (.observe i d q,.fulfilled (packet i))
        s [.settle d (.rejected (.testError i))]
  | notify {d v} : Dispatch f s (.report d,.fulfilled v)
      {s with done := s.done ++ [v]} [.settle d (.fulfilled undef)]
  | error {d v} : Dispatch f s (.report d,.rejected v)
      {s with done := s.done ++ [v]} [.settle d (.fulfilled undef)]

theorem dispatch_iff {f s j t ops} : dispatch f s j = some (t,ops) ↔ Dispatch f s j t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := j
    cases tag with
    | resume =>
      cases r with
      | fulfilled => exact .resume (resume_iff.mp h)
      | rejected => cases h
    | observe i d q =>
      cases r with
      | rejected => cases h
      | fulfilled v =>
        rw [dispatch,observe] at h
        obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
        rw [(Async.Value.same_iff ..).mp (AsyncEdge.guard_true ok)]
        cases eq : inspect s.here s.emitted i q <;> rw [eq] at h <;> cases h
        · exact .fail eq
        · exact .pass eq
    | report =>
      cases r <;> cases h
      · exact .notify
      · exact .error
  · intro h
    cases h with
    | resume step => exact resume_iff.mpr step
    | pass eq | fail eq =>
      rw [dispatch,observe,eq,AsyncEdge.allowed ((Async.Value.same_iff ..).mpr rfl)]
      rfl
    | _ => rfl

inductive Reaction (f : Nat) (s : State) (j : Job) : State → Ops → Prop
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

def rules (p : Program) : PromiseSpec.Client Task State where
  start := Initial p
  react := Reaction
  accept s := s.remaining = [] ∧ s.done = [undef] ∧ s.accepted = clients p.body ∧ s.path = order p.body

theorem no_request {xs : List Request} : xs.isEmpty = true ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons => constructor <;> intro h <;> cases h

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  change accepted p s = true ↔ _
  rw [accepted,Bool.and_eq_true,no_request,decide_eq_true_iff]
  rfl

def Interpreted (asyn : Bool) (source : String) :=
  ∃ ts p, LexedWith lexAll false source ts ∧ parse ts = some p ∧ p.asynchronous = asyn ∧
    match asyn with
    | false => Observed p
    | true => ∃ jobs, PromiseSpec.Conforms (rules p) jobs ∧ jobs.map mark = order p.body

theorem interpreted_iff {asyn source} : Interpreted asyn source ↔ Pass asyn source := by
  constructor
  · rintro ⟨ts,p,lex,parsed,flag,h⟩
    refine ⟨ts,p,lex,parsed,flag,?_⟩
    cases asyn with
    | false => exact h
    | true =>
      obtain ⟨jobs,ok,_⟩ := h
      exact (PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,ok⟩
  · rintro ⟨ts,p,lex,parsed,flag,h⟩
    refine ⟨ts,p,lex,parsed,flag,?_⟩
    cases asyn with
    | false => exact h
    | true =>
      obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
      obtain ⟨_,_,e⟩ := ok.execution (implements p)
      exact ⟨jobs,ok,(execution e).2.2.1⟩

end JsProof.Test262.AsyncYieldIdentifier
