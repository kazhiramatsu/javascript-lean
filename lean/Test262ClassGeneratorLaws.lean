import Test262Class

/- Observable generator scheduling. A new call only creates a suspended
   activation. A resume runs one segment, preserving the lexical frame
   on yield and making normal or abrupt exhaustion permanent. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Generators
open Values Objects

private theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem start_unchanged {h nextHeap : Store} {i : Invocation} {id : ObjectId}
    (created : start h i = some (id,nextHeap)) :
    ∃ a, h.node id = none ∧ status nextHeap id = some (.suspendedStart a) ∧
      nextHeap.extra.cell = h.extra.cell ∧ (∀ address, findSlot nextHeap address = findSlot h address) := by
  unfold start at created
  obtain ⟨source,_,created⟩ := splitBind created
  obtain ⟨functionId,_,created⟩ := splitBind created
  obtain ⟨⟨owner,body⟩,_,created⟩ := splitBind created
  cases receiver : i.receiver <;> rw [receiver] at created
  all_goals
    obtain ⟨r,_,created⟩ := splitBind created
    have eq : allocate h ⟨owner,r,i.arg,body⟩ = (id,nextHeap) := Option.some.inj created
    have result := suspended_start h ⟨owner,r,i.arg,body⟩
    rw [eq] at result
    exact ⟨_,result⟩

def Awaiting (h : Store) (id : ObjectId) (a : Activation) : Prop :=
  status h id = some (.suspendedStart a) ∨ status h id = some (.suspendedYield a)

theorem run_awaiting (f : Apply) {h : Store} {id : ObjectId} {a : Activation}
    (pending : Awaiting h id a) :
    next f h id = execute f h id a := by
  rcases pending with st | st <;> rw [next,st]

theorem executed (f : Apply) {h : Store} {id : ObjectId} {a : Activation}
    {b : Body} {rest : Option Activation} {out : Computed}
    (pending : Awaiting h id a) (parts : splitBody a = (b,rest))
    (ran : bodyRun f (transition h id .executing) (frame a) b = some out) :
    next f h id = some (finish id rest out) := by
  rw [run_awaiting f pending,execute,parts]
  change (bodyRun f (transition h id .executing) (frame a) b >>=
    fun value => some (finish id rest value)) = _
  rw [ran]
  rfl

theorem yielded (f : Apply) {h after : Store} {id : ObjectId} {a : Activation}
    {b : Body} {rest : List Body} {v : Datum}
    (pending : Awaiting h id a) (nonempty : a.body.yields = b::rest)
    (ran : bodyRun f (transition h id .executing) (frame a) b = some (.normal v,after)) :
    ∃ continuation resumed,
      next f h id = some (.normal ⟨v,false⟩,resumed) ∧
      status resumed id = some (.suspendedYield continuation) ∧
      frame continuation = frame a ∧
      continuation.body = ⟨rest,a.body.finish⟩ ∧
      resumed.extra.cell = after.extra.cell ∧
      (∀ address, findSlot resumed address = findSlot after address) := by
  let remainder := {a with body := {a.body with yields := rest}}
  refine ⟨remainder,transition after id (.suspendedYield remainder),
    ?_,status_transition _ _ _,rfl,rfl,rfl,fun _ => rfl⟩
  have parts : splitBody a = (b,some remainder) := by rw [splitBody,nonempty]
  exact executed f pending parts ran

-- This holds for both a generator with no yield and the final segment
-- after the last yield. A later next does not execute the body again.
theorem returned (f : Apply) {h after : Store} {id : ObjectId} {a : Activation}
    {v : Datum} (pending : Awaiting h id a) (last : a.body.yields = [])
    (ran : bodyRun f (transition h id .executing) (frame a) a.body.finish = some (.normal v,after)) :
    let done := transition after id .completed
    next f h id = some (.normal ⟨v,true⟩,done) ∧ status done id = some .completed ∧
    next f done id = some (.normal ⟨.undef,true⟩,done) := by
  refine ⟨?_,status_transition _ _ _,exhausted _ _ _⟩
  have parts : splitBody a = (a.body.finish,none) := by rw [splitBody,last]
  exact executed f pending parts ran

theorem thrown (f : Apply) {h after : Store} {id : ObjectId} {a : Activation}
    {error : Objects.Value} (pending : Awaiting h id a)
    (ran : bodyRun f (transition h id .executing) (frame a) (splitBody a).1 =
      some (.throwValue error,after)) :
    let done := transition after id .completed
    next f h id = some (.throwValue error,done) ∧ status done id = some .completed ∧
      done.extra.cell = after.extra.cell ∧ next f done id = some (.normal ⟨.undef,true⟩,done) := by
  refine ⟨?_,status_transition _ _ _,rfl,exhausted _ _ _⟩
  have parts : splitBody a = ((splitBody a).1,(splitBody a).2) := rfl
  exact executed f pending parts ran

theorem type_error (f : Apply) {h after : Store} {id : ObjectId} {a : Activation}
    (pending : Awaiting h id a)
    (ran : bodyRun f (transition h id .executing) (frame a) (splitBody a).1 =
      some (.typeError,after)) :
    let done := transition after id .completed
    next f h id = some (.typeError,done) ∧ status done id = some .completed ∧
      done.extra.cell = after.extra.cell ∧ next f done id = some (.normal ⟨.undef,true⟩,done) := by
  refine ⟨?_,status_transition _ _ _,rfl,exhausted _ _ _⟩
  have parts : splitBody a = ((splitBody a).1,(splitBody a).2) := rfl
  exact executed f pending parts ran

theorem same_next_required {f : Apply} {h final : Store} {source : Iteration}
    {part : Projection} {expected : Datum} {ss : List Statement}
    (done : Completes f h (.sameNext source part expected::ss) final) :
    ∃ r after, resume f h source = some (.normal r,after) ∧ r.project part = expected ∧
      Completes f after ss final := by
  cases done with
  | step observed passed rest =>
    rw [observe] at observed
    obtain ⟨⟨c,after⟩,hit,produced⟩ := splitBind observed
    cases c with
    | typeError | throwValue => cases produced
    | normal r =>
      have eq : (Observation.assertion (some true) (r.project part) expected,after) = _ :=
        Option.some.inj produced
      cases eq
      cases passed with
      | assertion accepted =>
        cases accepted with
        | sameValue equal => exact ⟨r,_,hit,(Harness.same_iff _ _).mp equal,rest⟩

end JsProof.Test262.Classes.Generators
