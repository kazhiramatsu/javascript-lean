import FlowTemporalStringPrecisionResult

/-!
A result belongs to an isolated lexical check, as in the original
Bound contract. The plan exercises the declaration, the uninitialized
read, initialization and the final read. It does not pretend these are
updates to the receiver's heap or to a shared lexical environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

open TemporalWorld (allocate allocate_iff)
open TemporalInvalidComposition (member member_step)
variable {name : String} {value : V} {global : Object}

def constant (strict : Bool) (global : Object) (name : String) (value : V) : Code S Unit :=
  let mode := TopLevel.Goal.script strict
  let k := key name
  let env := TopLevel.Env.mk global []
  match env.declare mode k .constant with
  | none => .blocked "result declaration failed"
  | some pending =>
    seq (ensure (pending.read mode k).isNone)
      (match pending.initialize k value with
       | none => .blocked "result initialization failed"
       | some ready => ensure (decide (ready.read mode k = some value ∧ ready.target = global)))

theorem constant_ok (strict : Bool) (global : Object) (name : String) (value : V) :
    Flow.Runs sys (constant strict global name value) w () w := by
  obtain ⟨s,t,decl,early,init,ready,same⟩ := TemporalStringPrecision.bound strict name value global
  unfold constant
  dsimp only
  rw [decl]
  dsimp only
  rw [early,init]
  dsimp only
  exact test_step.mpr ⟨rfl,ensure_iff.mpr ⟨decide_eq_true ⟨ready,same⟩,rfl⟩⟩

theorem constant_iff :
    Flow.Runs sys (constant strict global name value) w () t ↔
      Bound strict name value ∧ w = t := by
  constructor
  · intro ran
    exact ⟨TemporalStringPrecision.bound _ _ _,
      (TemporalWorld.deterministic (constant_ok _ _ _ _) ran).2⟩
  · rintro ⟨_,rfl⟩; exact constant_ok _ _ _ _

def method (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (q : Query) : Code S Unit :=
  seq (member r (site v.family) i) <| seq (ensure (r.calls r.fn)) <|
    seq (ensure q.bag.supplied) <| (allocate (q.bag.object r fn)).bind fun j =>
      seq (invoke r v i j q) (constant strict {} q.name (TemporalInvalid.text q.expected))

theorem method_iff :
    Flow.Runs sys (method strict r fn v i q) w () t ↔
      ∃ j, Observed strict r fn v i w q j t := by
  rw [method,member_step,test_step,test_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨lookup,callable,given,j,_,alloc,tail⟩
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp alloc
    obtain ⟨_,called,decl⟩ := seq_iff.mp tail
    obtain ⟨receiver,read,result,rfl⟩ := invoke_iff.mp called
    obtain ⟨bound,rfl⟩ := constant_iff.mp decl
    exact ⟨_,lookup,callable,receiver,given,(World.push_state w (q.bag.object r fn) none).1,rfl,rfl,read,result,bound⟩
  · rintro ⟨j,h⟩
    exact ⟨h.method,h.callable,h.supplied,j,t,allocate_iff.mpr ⟨h.position.symm,h.argument.symm⟩,
      seq_iff.mpr ⟨_,invoke_iff.mpr ⟨h.receiver,h.reads,h.result,rfl⟩,
        constant_iff.mpr ⟨h.constant,rfl⟩⟩⟩

theorem accepted_query (h : Observed strict r fn v i w q j t) : q.test v = true := by
  obtain ⟨cfg,read,_⟩ := h.reads
  rw [Query.test,Bool.and_eq_true,and_iff_right h.supplied,evaluated read]
  exact (reply_iff h.receiver read).mp h.result

end JsProof.Test262.TemporalStringPrecisionComposition
