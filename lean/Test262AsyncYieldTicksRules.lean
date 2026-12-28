import Test262AsyncYieldTicksResumeRules

/-!
Ticks, generator observers and await callbacks share the same FIFO.
Only a comparison that matches the log can settle its child normally.
A terminal rejection is reported with its value, just like fulfillment.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldTicks
open Async (Outcome unitResult)

def ticket (s : State) := num (s.heap.extra.length + 1)

inductive Dispatch (p : Program) (fresh : Nat) (s : State) : Job → State → Ops → Prop
  | tick {slot label x} : Dispatch p fresh s (.tick slot label,.fulfilled x)
      {s with heap := emit s.heap label} [settle slot (ticket s)]
  | observer {id slot label} : Dispatch p fresh s (.observer id slot label,.fulfilled (packet id))
      {s with heap := emit s.heap label} [settle slot (ticket s)]
  | resume {action v t ops} : Resume fresh s v action t ops →
      Dispatch p fresh s (.resume action,.fulfilled v) t ops
  | same {slot x} : s.heap.extra.map Tag.text = p.expected →
      Dispatch p fresh s (.compare slot,.fulfilled x)
        {s with compared := some s.heap.extra} [settle slot undef]
  | different {slot x} : s.heap.extra.map Tag.text ≠ p.expected →
      Dispatch p fresh s (.compare slot,.fulfilled x)
        {s with compared := some s.heap.extra} [.settle slot (.rejected (.testError 0))]
  | finish {slot v} : Dispatch p fresh s (.notify slot,.fulfilled v)
      {s with done := s.done ++ [v]} [settle slot undef]
  | error {slot e} : Dispatch p fresh s (.notify slot,.rejected e)
      {s with done := s.done ++ [e]} [settle slot undef]

theorem emitted {s label slot} :
    push s slot label = some ({s with heap := emit s.heap label}, [settle slot (ticket s)]) := by
  rw [push,ticket]
  change some (_, [settle slot (num (s.heap.extra ++ [label]).length)]) = _
  rw [List.length_append]
  rfl

theorem dispatch_iff {p f s j t ops} :
    dispatch p f s j = some (t,ops) ↔ Dispatch p f s j t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := j
    cases tag with
    | tick slot label =>
      cases r with
      | rejected => cases h
      | fulfilled => rw [dispatch,emitted] at h; cases h; exact .tick
    | observer id slot label =>
      cases r with
      | rejected => cases h
      | fulfilled v =>
        rw [dispatch] at h
        obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some h
        have same := (Async.Value.same_iff ..).mp (AsyncEdge.guard_true eq)
        rw [emitted] at h
        cases h
        rw [same]
        exact .observer
    | resume =>
      cases r with
      | fulfilled => exact .resume (resume_iff.mp h)
      | rejected => cases h
    | compare =>
      cases r with
      | rejected => cases h
      | fulfilled =>
        rw [dispatch,assertion] at h
        by_cases eq : s.heap.extra.map Tag.text = p.expected
        · dsimp only at h
          rw [ite_eq_left eq] at h
          cases h
          exact .same eq
        · dsimp only at h
          rw [ite_eq_right eq] at h
          cases h
          exact .different eq
    | notify =>
      cases r <;> cases h
      · exact .finish
      · exact .error
  · intro h
    cases h with
    | tick => exact emitted
    | observer =>
      rw [dispatch,AsyncEdge.allowed ((Async.Value.same_iff ..).mpr rfl)]
      exact emitted
    | resume h => exact resume_iff.mpr h
    | same eq =>
      rw [dispatch,assertion]
      dsimp only
      rw [ite_eq_left eq]
      rfl
    | different neq =>
      rw [dispatch,assertion]
      dsimp only
      rw [ite_eq_right neq]
    | _ => rfl

inductive Reaction (p : Program) (f : Nat) (s : State) (j : Job) : State → Ops → Prop
  | record {t ops} : Dispatch p f s j t ops →
      Reaction p f s j {t with path := s.path ++ [j.1]} ops

theorem reaction_iff {p f s j t ops} :
    handle p f s j = some (t,ops) ↔ Reaction p f s j t ops := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .record (dispatch_iff.mp step)
  · rintro ⟨step⟩
    rw [handle,dispatch_iff.mpr step]
    rfl

def rules (p : Program) : PromiseSpec.Client Task State where
  start := Initial p.form
  react := Reaction p
  accept s := s.pending = none ∧ s.done = [undef] ∧ s.compared = some s.heap.extra

theorem no_pending {x : Option Pending} : x.isNone = true ↔ x = none := by
  cases x with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some => constructor <;> intro h <;> cases h

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  change accepts s = true ↔ _
  rw [accepts,Bool.and_eq_true,no_pending,decide_eq_true_iff]
  rfl

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ jobs.map Prod.fst = history p.form ∧
    (labels p.form).map Tag.text = p.expected

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted,_⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    obtain ⟨_,_,e⟩ := ok.execution (implements p)
    obtain ⟨order,_,same,_⟩ := execution e
    exact ⟨ts,p,jobs,lex,parsed,ok,order,same⟩

end JsProof.Test262.AsyncYieldTicks
