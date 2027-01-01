import FlowGeneratorMetaCreate

/-!
Generator creation reads the current prototype. Only next enters a
suspended body. Store the new iterator state before allocating the reply.
The restricted profile has at most one yield per dynamic function.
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

open GeneratorMeta (key currentPrototype num resultObject)

def beginCall (i : ObjectId) (frame : Frame) : Code V :=
  .read fun h =>
    fetch (h.data i (key "prototype")) fun v =>
      let next := object (fresh (.iterator (.start frame)) {prototype := some (currentPrototype v)})
      match frame.code.body with
      | .capture _ => insist frame.receiver.isSome next
      | _ => next

def yieldSum (f : Frame) (x y : String) : Code (Option V) :=
  fetch (f.argument x) fun
    | .number a => fetch (f.argument y) fun
        | .number b => fetch (CallbackScripts.exactAdd a b) fun r =>
            .done (some (.primitive (.number r)))
        | _ => .blocked "numeric second formal expected"
    | _ => .blocked "numeric first formal expected"

def body (f : Frame) : Code (Option V) :=
  match f.code.body with
  | .empty => .done none
  | .capture dst => fetch f.receiver fun r => .read fun s =>
      fetch (s.assign dst (.object r)) fun t => .write t (.done none)
  | .discard x => fetch (f.argument x) fun _ => .done none
  | .yieldNumber n => .done (some (num n))
  | .yieldSum x y => yieldSum f x y

def reply (i : ObjectId) (v : Option V) : Code V := .read fun s =>
  .write (s.mark i (.iterator (if v.isSome then .suspended else .done))) <|
    object (fresh .plain (resultObject (v.getD .undef) v.isNone))

def resume (i : ObjectId) : Code V :=
  .read fun s => fetch (s.validator (.object i)) fun
    | .start f => (body f).bind (reply i)
    | .suspended | .done => reply i none

def invoke (i : ObjectId) (receiver : Option ObjectId) (args : List Datum) : Code V :=
  .read fun h =>
    match h.role i with
    | .generatorCtor => dynamic args
    | .generator c => beginCall i ⟨c,receiver,args⟩
    | .request .next => fetch receiver resume
    | _ => .blocked "unsupported callable"

theorem begin_eq (i : ObjectId) (f : Frame) (s : World) :
    effect (beginCall i f) s = s.beginCall i f := by
  rw [beginCall,effect,World.beginCall]
  cases s.data i (key "prototype") with
  | none => rfl
  | some v =>
    cases f.code.body <;>
      simp only [fetch,Option.bind_eq_bind,Option.bind]
    all_goals first | rfl | (cases f.receiver <;> rfl)

theorem body_eq (f : Frame) (s : World) : effect (body f) s = GeneratorMeta.runBody s f := by
  rw [body,GeneratorMeta.runBody]
  cases f.code.body with
  | empty | yieldNumber => rfl
  | discard x => dsimp only; cases f.argument x <;> rfl
  | capture dst =>
    cases f.receiver with
    | none => rfl
    | some r =>
      change effect (fetch (s.assign dst (.object r)) _) s =
        (s.assign dst (.object r) >>= fun t => some (none,t))
      cases s.assign dst (.object r) <;> rfl
  | yieldSum x y =>
    dsimp only
    rw [yieldSum]
    rcases f.argument x with _|d
    · rfl
    cases d with
    | number a =>
      rcases f.argument y with _|d
      · rfl
      cases d with
      | number b =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind]
        cases CallbackScripts.exactAdd a b <;> rfl
      | _ => rfl
    | _ => rfl

theorem reply_eq (i : ObjectId) (v : Option V) (s : World) :
    effect (reply i v) s = some (GeneratorMeta.reply s i v) := rfl

theorem resume_eq (i : ObjectId) (s : World) : effect (resume i) s = GeneratorMeta.resume s i := by
  rw [resume,effect,GeneratorMeta.resume]
  rcases s.validator (.object i) with _|phase
  · rfl
  cases phase with
  | start f =>
    change effect ((body f).bind (reply i)) s =
      (GeneratorMeta.runBody s f >>= fun r => some (GeneratorMeta.reply r.2 i r.1))
    rw [Flow.Linear.sequence,body_eq]
    cases GeneratorMeta.runBody s f <;> rfl
  | _ => rfl

theorem invoke_eq (i : ObjectId) (receiver : Option ObjectId) (args : List Datum) (s : World) :
    effect (invoke i receiver args) s = s.apply i receiver args := by
  rw [invoke,effect,World.apply]
  cases s.role i with
  | generatorCtor => exact dynamic_eq args s
  | generator _ => exact begin_eq _ _ _
  | request m =>
    cases m with
    | next => cases receiver with
      | none => rfl
      | some i => exact resume_eq i s
    | _ => rfl
  | _ => rfl

end JsProof.Test262.GeneratorMetaComposition
