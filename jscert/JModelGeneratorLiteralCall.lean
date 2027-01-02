import JModelGeneratorLiteralBody

/-!
An explicit next request resolves the inherited data property before
executing the generator body. A mismatch between invocation protocol
and suspended state prevents any successful completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open GeneratorMeta (key)
open Objects (ObjectId)

def finish (v : V) : Task V :=
  emit fun t => let (i,u) := t.allocate (GeneratorMeta.resultObject v true)
                (.object i,u)

def step (id : ObjectId) (f : LiteralMethod.Frame) : Task V :=
  .read fun h => fetch (Objects.search h id (key "next") h.nodes.length) fun
    | some hit =>
      match hit.descriptor with
      | .data (.object next) .. =>
        insist (next == GeneratorMeta.Method.next.id) ((body f).bind finish)
      | _ => .blocked "next is not a data method"
    | _ => .blocked "missing next"

theorem step_eq (h : Store) (id : ObjectId) (f : LiteralMethod.Frame) :
    effect (step id f) h = LiteralMethod.step h id f := by
  rw [step,effect,Flow.Linear.lookup,LiteralMethod.step]
  cases Objects.search h id (key "next") h.nodes.length with
  | none => rfl
  | some maybe =>
    cases maybe with
    | none => rfl
    | some hit =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases hit.descriptor with
      | accessor => rfl
      | data v =>
        cases v with
        | primitive | symbol => rfl
        | object next =>
          dsimp only
          rw [Flow.Linear.test,sequence,body_eq]
          cases next == GeneratorMeta.Method.next.id with
          | false => rfl
          | true =>
            cases LiteralMethod.execute h f with
            | none => rfl
            | some pair => cases pair; rfl

def useResult (requested : Bool) : Response → Task V
  | .returned v => if requested then .blocked "ordinary result" else .done v
  | .suspended i f => if requested then step i f else .blocked "suspended result"

theorem used (h : Store) (requested : Bool) (r : Response) :
    effect (useResult requested r) h = use h requested r := by
  cases requested <;> cases r <;> first | rfl | exact step_eq _ _ _

def call (id : ObjectId) (recv : AsyncActivation.Receiver) (args : List V)
    (requested : Bool) : Task V :=
  (invoke id recv args).bind (useResult requested)

theorem call_eq (h : Store) (id : ObjectId) (recv : AsyncActivation.Receiver)
    (args : List V) (requested : Bool) :
    effect (call id recv args requested) h = LiteralMethod.call h id recv args requested := by
  rw [call,sequence,invoked,LiteralMethod.call]
  cases LiteralMethod.invoke h id recv args with
  | none => rfl
  | some pair => cases pair; exact used _ _ _

theorem call_iff {h t : Store} {id : ObjectId} {recv : AsyncActivation.Receiver}
    {args : List V} {requested : Bool} {v : V} :
    Ends (call id recv args requested) h v t ↔
      LiteralMethod.call h id recv args requested = some (v,t) := by
  rw [relation,runs_iff,call_eq]

end JsProof.JSCert.Registered.LiteralPlan
