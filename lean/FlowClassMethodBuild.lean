import FlowClassMethodEntry
import Test262SuperMethodLookup

/-! Class declarations allocate constructors and prototypes in order.
    Object literal prototypes are instead installed after construction.
    The assignments creating test data observe strict mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def assign (strict : Bool) (id : ObjectId) (k : String) (v : Text) : Code Unit :=
  (Flow.OrdinaryReference.assign plain noCalls strict (.object id,str k) (data v)).bind fun
    | .normal _ => .done ()
    | _ => .blocked "assignment failed"

theorem assign_effect (strict id k v h) :
    effect (assign strict id k v) h =
      (define strict h id k v).map fun t => ((),t) := by
  unfold assign define
  rw [sequence,effect_of_implements
    (Flow.OrdinaryReference.assign_iff no_calls strict (.object id,str k) (data v))]
  cases Objects.Assignment.Property.write plain strict h (.object id,str k) (data v) with
  | none => rfl
  | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

def connect (id base : ObjectId) : Code Unit :=
  (Flow.ObjectEffect.lift (fun h =>
    Objects.Prototypes.objectSet Objects.Proxies.inert h (.object id) (.object base))).bind fun
    | .normal v => insist (decide (v = .object id)) (.done ())
    | _ => .blocked "invalid prototype"

theorem connect_effect (id base h) :
    effect (connect id base) h = (parent h id base).map fun t => ((),t) := by
  unfold connect parent
  rw [sequence,effect_of_implements (Flow.ObjectEffect.atomic _)]
  cases Objects.Prototypes.objectSet Objects.Proxies.inert h (.object id) (.object base) with
  | none => rfl
  | some r =>
    rcases r with ⟨v,t⟩
    cases v with
    | normal v =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = .object id) <;> rfl
    | _ => rfl

def classData (strict : Bool) (d : Data) : Code Chain :=
  (layout none).bind fun a =>
  (layout (some a)).bind fun b =>
  (layout (some b)).bind fun c =>
  (installMethod .cls c.prototype).bind fun fn =>
  (assign strict a.prototype "fromA" d.baseA).bind fun _ =>
  (assign strict a.prototype "fromB" d.baseB).bind fun _ =>
  (assign strict b.prototype "fromB" d.middleB).bind fun _ =>
  (assign strict c.prototype "fromA" d.ownA).bind fun _ =>
  (assign strict c.prototype "fromB" d.ownB).bind fun _ =>
    .read fun t => .done ⟨a.prototype,b.prototype,c.prototype,fn,t⟩

def objectData (d : Data) : Code Chain :=
  (make (ordinary [(key "fromA",data d.baseA),(key "fromB",data d.baseB)])).bind fun a =>
  (make (ordinary [(key "fromB",data d.middleB)])).bind fun b =>
  (connect b a).bind fun _ =>
  (make (ordinary [(key "fromA",data d.ownA),(key "fromB",data d.ownB)])).bind fun obj =>
  (installMethod .literal obj).bind fun fn =>
  (connect obj b).bind fun _ =>
    .read fun t => .done ⟨a,b,obj,fn,t⟩

theorem class_effect (strict d) :
    effect (classData strict d) Delete.initial =
      (d.classes strict).map (fun c => (c,c.heap)) := by
  rfl

theorem object_effect (d) :
    effect (objectData d) Delete.initial = d.objects.map (fun c => (c,c.heap)) := by
  rfl

def dataChain (strict : Bool) (host : Host) (d : Data) : Code Chain :=
  match host with
  | .cls => classData strict d
  | .literal => objectData d

theorem data_effect (strict host d) :
    effect (dataChain strict host d) Delete.initial =
      (d.build strict host).map (fun c => (c,c.heap)) := by
  cases host
  · exact class_effect strict d
  · exact object_effect d

end JsProof.Test262.SuperMethod.MethodFlow
