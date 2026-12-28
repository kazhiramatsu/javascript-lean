import Test262WeakTargetArguments

/-!
An accessor is dispatched on the exact newTarget and no arguments.
The abrupt branch increments the source counter before allocating a
Test262Error instance. The observer resolves the thrown constructor
through its actual prototype, as in the pinned assert.throws helper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World functionObject)
open WeakLife (Brand Operand proto eval)
open Weak (Action Frame)
open KeyedTable (verifyRead)

set_option exponentiation.threshold 4096

abbrev Result := Objects.Outcome ObjectBox.State V

def raise (h : World) : Result :=
  let (id,t) := h.allocate errorInstance
  (.throwValue (.object id),t)

def perform (h : World) : Getter → Result
  | .array =>
    match ObjectBox.read h ObjectBox.Brand.array.ctor protoKey with
    | some v => (.normal v,h)
    | none => (.typeError,h)
  | .abrupt x =>
    match ClassDefault.increment h x with
    | some t => raise t
    | none => (.typeError,h)

def dispatch (s : State) : Calls ObjectBox.State := fun fn receiver args h =>
  match s.hook with
  | none => (.typeError,h)
  | some b =>
    if fn = b.getter ∧ receiver = .object b.wrapper ∧ args = [] then
      perform h b.body
    else (.typeError,h)

def Failed (s : State) (id : ObjectId) (h : World) (v : V) (t : World) :=
  ∃ b x u i, s.hook = some b ∧ b.wrapper = id ∧ b.body = .abrupt x ∧
    ClassDefault.increment h x = some u ∧
    u.allocate errorInstance = (i,t) ∧ v = .object i ∧ u.node i = none ∧ t.node i = some errorInstance

theorem callback_error {s fn id h v t}
    (ok : dispatch s fn (.object id) [] h = (.throwValue v,t)) : Failed s id h v t := by
  unfold dispatch at ok
  split at ok
  · cases ok
  next b hit =>
    split at ok
    next same =>
      have owner := (Objects.Value.object.inj same.2.1).symm
      unfold perform at ok
      split at ok
      · split at ok <;> cases ok
      next name body =>
        split at ok
        next u changed =>
          cases ok
          exact ⟨b,name,u,_,hit,owner,body,changed,rfl,rfl,
            u.allocate_fresh errorInstance,u.node_allocate errorInstance⟩
        · cases ok
    · cases ok

theorem read_error {s id h d v t}
    (ok : Objects.Read (dispatch s) h (.object id) d (.throwValue v,t)) : Failed s id h v t := by
  generalize eq : (Completion.throwValue v,t) = out at ok
  cases ok with
  | getter => exact callback_error eq.symm
  | _ => cases eq

theorem failure_origin {s id h v t}
    (ok : Objects.Get (dispatch s) h id protoKey (.object id) 1 (.throwValue v,t)) :
    Failed s id h v t := by
  obtain ⟨_,_,read⟩ := ok
  exact read_error read

theorem first_count : Compound.ArithmeticNumber.sum (.ofNat 0) (.ofNat 1) = some (.ofNat 1) := by
  decide +kernel

theorem once {s id h v t}
    (ok : Objects.Get (dispatch s) h id protoKey (.object id) 1 (.throwValue v,t))
    (starts : ∀ b x, s.hook = some b → b.body = .abrupt x → ObjectBox.lookup h x = some (num 0)) :
    ∃ x, ObjectBox.lookup h x = some (num 0) ∧ t.extra.locals = (x,num 1)::h.extra.locals := by
  obtain ⟨b,x,u,i,slot,_,body,inc,allocation,_⟩ := failure_origin ok
  have zero := starts b x slot body
  refine ⟨x,zero,?_⟩
  have step : ClassDefault.increment h x = some (ObjectBox.put h x (num 1)) := by
    rw [ClassDefault.increment,zero]
    exact repack rfl (repack first_count rfl)
  have eq : ObjectBox.put h x (num 1) = u := Option.some.inj (step.symm.trans inc)
  subst u
  cases allocation
  rfl
end JsProof.Test262.WeakTarget
