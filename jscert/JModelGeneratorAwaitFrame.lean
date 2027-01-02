import JModelGeneratorLiteralCall
import JModelGeneratorAwaitObserve

/-!
The static-block clients evaluate standalone function expressions,
including base constructors. A base call allocates a receiver from the
prototype slot, then requires the empty return before exposing it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AwaitBinding
open Test262 GeneratorAwait Flow.Linear AsyncMachine
open GeneratorMeta (V key)
open LiteralMethod (initial)
open Objects (ObjectId)

def allocate (kind : Form) (name : String) (arity : Nat)
    (strict : Bool) (code : LiteralMethod.Body) : Task ObjectId :=
  emit fun h =>
    let f := reserve h kind name arity strict code
    (f.id,f.heap)

def receiver (id : ObjectId) : Task ObjectId :=
  .read fun h => fetch (LiteralMethod.value h id (key "prototype")) fun
    | .object proto => emit fun t => t.allocate {prototype := some proto}
    | _ => .blocked "missing constructor prototype"

def base (id : ObjectId) : Task V :=
  (receiver id).bind fun self =>
  (LiteralPlan.call id (.explicit self) [] false).bind fun
    | .primitive .undef => .done (.object self)
    | _ => .blocked "unexpected constructor result"

def useFrame (kind : Form) (id : ObjectId) : Task V :=
  match kind with
  | .base => base id
  | _ => LiteralPlan.call id .absent [] kind.star

theorem called (f : Layout) (kind : Form) :
    effect (useFrame kind f.id) f.heap = usingFrame f kind := by
  cases kind with
  | generator | ordinary => exact LiteralPlan.call_eq _ _ _ _ _
  | base =>
    rw [useFrame,base,sequence,receiver,effect,Flow.Linear.lookup,usingFrame]
    cases LiteralMethod.value f.heap f.id (key "prototype") with
    | none => rfl
    | some v =>
      cases v with
      | object proto =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [emit_effect]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [sequence,LiteralPlan.call_eq]
        let pair := f.heap.allocate {prototype := some proto}
        cases LiteralMethod.call pair.2 f.id (.explicit pair.1) [] false with
        | none => rfl
        | some result =>
          obtain ⟨v,u⟩ := result
          cases v with
          | primitive d => cases d <;> rfl
          | _ => rfl
      | _ => rfl

def identityCall (strict : Bool) (v : V) : Task V :=
  (allocate .ordinary "foo" 1 strict (.identity false)).bind fun id =>
  (LiteralPlan.call id .absent [v] false).bind fun x =>
    .read fun t => insist (decide (t.extra.events = [.body])) (.done x)

theorem identity_iff {strict : Bool} {v x : V} :
    (∃ t, Ends (identityCall strict v) initial x t) ↔ identity strict v = some x := by
  rw [identity]
  let f := reserve initial .ordinary "foo" 1 strict (.identity false)
  have called : effect (identityCall strict v) initial =
      ((LiteralMethod.call f.heap f.id .absent [v] false) >>= fun pair =>
        (guard (decide (pair.2.extra.events = [.body])) : Option Unit) >>=
          fun _ => some pair) := by
    rw [identityCall,sequence,allocate,emit_effect]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,LiteralPlan.call_eq]
    cases LiteralMethod.call f.heap f.id .absent [v] false with
    | none => rfl
    | some p => cases p; exact Flow.Linear.test _ _ _
  constructor
  · rintro ⟨t,run⟩
    have ok := runs_iff.mp (relation.mp run)
    rw [called] at ok
    obtain ⟨⟨u,w⟩,result,check⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,log,seen⟩ := GeneratorMeta.unpack check
    cases seen
    exact GeneratorMeta.repack result (GeneratorMeta.repack log rfl)
  · intro ok
    obtain ⟨⟨u,w⟩,result,check⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,log,seen⟩ := GeneratorMeta.unpack check
    cases seen
    refine ⟨w,relation.mpr (runs_iff.mpr ?_)⟩
    rw [called]
    exact GeneratorMeta.repack result (GeneratorMeta.repack log rfl)

end JsProof.JSCert.Registered.AwaitBinding
