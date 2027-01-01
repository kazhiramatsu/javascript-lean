import FlowGeneratorMetaProbe

/-!
A failed predicate blocks a path. A TypeError allocates a
fresh error in the current realm. Inherited restrictions must come from
the accessor call with the original receiver and the correct operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (Reason Raised Method key poisonCall failAt)

def raised (r : Raised) : Raised × World := (r,r.final)

def fail (reason : Reason) : Code Raised :=
  (fresh .partialObject {}).bind fun i => .read fun h => .done ⟨reason,i,h⟩

def notConstructor (i : ObjectId) : Code Raised :=
  .read fun h => insist (!(h.role i).constructible) (fail (.nonConstructor i))

def invalid (m : Method) (r : Seen) (arg : Option Datum) : Code Raised :=
  .read fun h => insist (h.validator r.value).isNone (fail (.invalidReceiver m r.value arg))

def poison {A : Type} (reason : Reason)
    (op : GeneratorMeta.Store → Option (Objects.Outcome Unit A)) : Code Raised :=
  (storeOp op).bind fun
    | .typeError => fail reason
    | _ => .blocked "expected restricted accessor error"

def restricted (i : ObjectId) (field : String) (write : Bool) : Code Raised :=
  .read fun h =>
    match h.role i with
    | .generator _ =>
      if write then (literal none).bind fun v =>
        poison (.inherited i field true) (fun s => Objects.set poisonCall s i (key field) v (.object i) 12)
      else
        poison (.inherited i field false) (fun s => Objects.get poisonCall s i (key field) (.object i) 12)
    | _ => .blocked "generator object required"

theorem fail_eq (reason : Reason) (s : World) :
    effect (fail reason) s = some (raised (failAt s reason)) := rfl

theorem notConstructor_eq (i : ObjectId) (s : World) :
    effect (notConstructor i) s = (s.constructError i).map raised := by
  rw [notConstructor,effect,World.constructError]
  cases (!(s.role i).constructible) <;> rfl

theorem invalid_eq (m : Method) (r : Seen) (arg : Option Datum) (s : World) :
    effect (invalid m r arg) s = (s.receiverError m r.value arg).map raised := by
  rw [invalid,effect,World.receiverError]
  cases (s.validator r.value).isNone <;> rfl

theorem poison_eq {A : Type} (reason : Reason)
    (op : GeneratorMeta.Store → Option (Objects.Outcome Unit A)) (s : World) :
    effect (poison reason op) s = (do
      let (.typeError,t) ← op s.heap | none
      return failAt {s with heap := t} reason).map raised := by
  rw [poison,Flow.Linear.sequence,store_eq]
  rcases op s.heap with _|⟨out,t⟩
  · rfl
  cases out <;> rfl

theorem restricted_eq (i : ObjectId) (x : String) (write : Bool) (s : World) :
    effect (restricted i x write) s = (s.restricted i x write).map raised := by
  rw [restricted,effect,World.restricted]
  cases s.role i with
  | generator _ =>
    dsimp only
    cases write with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),poison_eq]
      rcases Objects.get poisonCall s.heap i (key x) (.object i) 12 with _|⟨out,u⟩
      · rfl
      cases out <;> rfl
    | true =>
      rw [ite_eq_left rfl,Flow.Linear.sequence,literal_eq]
      rcases s.literal none with _|⟨v,t⟩
      · rfl
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [poison_eq]
      rcases Objects.set poisonCall t.heap i (key x) v (.object i) 12 with _|⟨out,u⟩
      · rfl
      cases out <;> rfl
  | _ => rfl

end JsProof.Test262.GeneratorMetaComposition
