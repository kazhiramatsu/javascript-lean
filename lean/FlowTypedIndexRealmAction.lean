import FlowTypedIndexRealmInvoke

/-! A reservation accompanies each command. Definitions need the
matching descriptor, while reads, deletions, and assignments retain
the current register without inspecting it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}
variable {e : Env S} {prior slot : Register} {op : Operation}

def action (e : Env S) (a : Snapshot) (op : Operation) (slot : Register) :
    Flow.Linear.Query.Op Unit :=
  match op with
  | .probe q => TypedArrayIndexComposition.query a q
  | .delete k expected =>
    require (numeric k = true ∧ expected = true) <|
      checkCall e.ordinary (TypedArrayDeleteComposition.remove a k) (fun ok => ok = expected)
  | .put k value => put e a k value
  | .define owner expected before after => fetch slot fun pair =>
    require (pair.1 = before) (define e a owner expected after pair.2)

theorem required {p : Prop} [Decidable p] {x : Flow.Linear.Query.Op Unit} :
    eval (require p x) = some () ↔ p ∧ eval x = some () := by
  rw [← Flow.Linear.Query.trace,Flow.VM.execution_iff,Flow.Linear.require_iff,
    ← Flow.VM.execution_iff,Flow.Linear.Query.trace]

theorem reservation {owner expected : Site} {src dst : Key} (ok : Valid live prior) :
    eval (reserve live prior (.define owner expected src dst)) = some slot ↔
    ∃ x, Captured live src x ∧ slot = some (src,x) := by
  rw [reserve,Flow.Linear.Query.bind]
  constructor
  · intro run
    obtain ⟨x,hit,last⟩ := Objects.Assign.bind_some_iff.mp run
    cases last
    exact ⟨x,(remember_iff ok).mp hit,rfl⟩
  · rintro ⟨x,hit,rfl⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨x,(remember_iff ok).mpr hit,rfl⟩

theorem valid_next (ok : Valid live prior)
    (reserved : eval (reserve live prior op) = some slot) : Valid live slot := by
  cases op with
  | define =>
    obtain ⟨_,hit,rfl⟩ := (reservation ok).mp reserved
    exact hit
  | probe | delete | put => cases reserved; exact ok

theorem answer_iff (ok : Valid live prior) (off : a.record.capacity = .detached) :
    (∃ next, eval (reserve live prior op) = some next ∧ eval (action e a op next) = some ()) ↔
    Answer live a op := by
  cases op with
  | probe q =>
    constructor
    · rintro ⟨_,_,run⟩
      exact .probe (TypedArrayIndexComposition.query_iff.mp run)
    · intro answer
      cases answer with
      | probe hit => exact ⟨prior,rfl,TypedArrayIndexComposition.query_iff.mpr hit⟩
  | put key v =>
    exact ⟨fun ⟨_,_,run⟩ => (put_iff off).mp run,fun done => ⟨prior,rfl,(put_iff off).mpr done⟩⟩
  | delete key expected =>
    constructor
    · rintro ⟨next,_,run⟩
      obtain ⟨⟨numeric,rfl⟩,_⟩ := required.mp run
      obtain ⟨n,tag⟩ := numeric_iff.mp numeric
      exact .delete tag (TypedArrayDelete.detached tag off)
    · intro answer
      cases answer with
      | delete tag all =>
        exact ⟨prior,rfl,required.mpr ⟨⟨numeric_iff.mpr ⟨_,tag⟩,rfl⟩,call_iff.mpr
          ⟨true,_,Flow.VM.execution_iff.mpr (TypedArrayDeleteComposition.remove_iff.mpr
            (all e.ordinary)),rfl⟩⟩⟩
  | define owner expected before after =>
    constructor
    · rintro ⟨next,reserved,ran⟩
      obtain ⟨x,hit,rfl⟩ := (reservation ok).mp reserved
      rw [action,fetch,required,define_iff off] at ran
      obtain ⟨_,⟨n,tag⟩,refusal⟩ := ran
      exact .define hit tag refusal
    · intro answer
      cases answer with
      | define read tag refusal =>
        exact ⟨_,(reservation ok).mpr ⟨_,read,rfl⟩,required.mpr
          ⟨rfl,(define_iff off).mpr ⟨⟨_,tag⟩,refusal⟩⟩⟩

end JsProof.Test262.TypedArrayIndexRealmComposition
