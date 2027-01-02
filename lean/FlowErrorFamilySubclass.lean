import FlowErrorFamilyInvoke

/-!
A derived class owns a fresh prototype and a separate constructor.
Only the constructor is bound locally. Prototype customization is an
ordinary assignment, with the prototype itself as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorFamilyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ErrorFamily (World Family Role Message Term Expect Helpers Command Event)
open GeneratorMeta (V key str flag fn link)
open Objects (ObjectId Descriptor Key)
open Values (Text)
variable {s t : World} {i : ObjectId} {x : String} {v : V} {m : Message}

theorem feed_store {A : Type} {w : World} {p : Code World A} {out : Option A}
    {k : A → Code World Unit} {f : A → Option World}
    (h : effect p w = out.map fun a => (a,w))
    (next : ∀ a, store (k a) w = f a) :
    store (p.bind k) w = (out >>= f) := by
  rw [store_bind,h]
  cases out with
  | none => rfl
  | some a => exact next a

def subclass (name : String) (base : Family) (p : ObjectId) : Code World ObjectId :=
  .read fun h =>
    (fresh .childProto (ErrorFamily.childObject p (h.heap.nodes.length + 1))).bind fun j =>
      fresh (.derived base) (fn base.ctor name 0 [link j false])

theorem subclass_eq (name : String) (base : Family) (p : ObjectId) (h : World) :
    effect (subclass name base p) h = some (h.subclass name base p) := by
  rw [subclass,effect,sequence,fresh_eq]
  rfl

def extend (name : String) (base : Family) : Code World Unit :=
  (prototype base.ctor).bind fun p =>
    (subclass name base p).bind fun j => register name (.object j)

theorem extend_eq (name : String) (base : Family) (h : World) :
    store (extend name base) h = h.extend name base := by
  rw [extend,World.extend]
  apply feed_store (prototype_eq ..)
  intro p
  rw [store_bind,subclass_eq]
  exact register_eq ..

def update (p : ObjectId) (msg : Text) : Code World Unit :=
  (heap.lift id (Flow.OrdinaryAccess.set (AnnexIteration.fire GeneratorMeta.poisonCall)
    p (key "message") (.primitive (.text msg)) (.object p) 12)).bind fun
    | .normal true => .done ()
    | _ => .blocked "prototype assignment must succeed"

theorem update_eq (p : ObjectId) (msg : Text) (h : World) :
    store (update p msg) h = (do
      let (.normal true,u) ← Objects.set GeneratorMeta.poisonCall h.heap p (key "message")
        (.primitive (.text msg)) (.object p) 12 | none
      return {h with heap := u}) := by
  rw [update,store_bind,lift_eq,implementation_eq (Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models GeneratorMeta.poisonCall) ..)]
  dsimp only [heap,projection]
  rcases Objects.set GeneratorMeta.poisonCall h.heap p (key "message")
    (.primitive (.text msg)) (.object p) 12 with _|⟨out,_⟩
  · rfl
  · cases out with
    | normal b => cases b <;> rfl
    | _ => rfl

def customize (name : String) (msg : Text) : Code World Unit :=
  (findName name).bind fun
    | .object j => .read fun h =>
      match h.role j with
      | .derived _ => (prototype j).bind fun p => .read fun u =>
        match u.role p with
        | .childProto => update p msg
        | _ => .blocked "ordinary derived prototype expected"
      | _ => .blocked "derived class expected"
    | _ => .blocked "object binding expected"

theorem customize_eq (name : String) (msg : Text) (h : World) :
    store (customize name msg) h = h.customize name msg := by
  rw [customize,World.customize]
  apply feed_store (findName_eq ..)
  intro a
  cases a with
  | object j =>
    dsimp only [store_read]
    cases h.role j with
    | derived =>
      apply feed_store (prototype_eq ..)
      intro p
      dsimp only [store_read]
      cases h.role p with
      | childProto => exact update_eq ..
      | _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.ErrorFamilyComposition
