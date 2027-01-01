import FlowClassDefaultLayout
import Test262ClassDefaultBase

/-! Base constructors use ordinary [[Set]] so a failed assignment
    blocks the remaining constructor body. Argument capture allocates
    a visible argument object after storing this when requested. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def field (self : ObjectId) (name : String) (v : V) : Code Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.set noCalls self (key name) v (.object self) h.nodes.length).bind fun
    | .normal true => .done ()
    | _ => .blocked "field assignment failed"

theorem field_effect (self name v h) :
    effect (field self name v) h = (putField h self name v).map (fun t => ((),t)) := by
  rw [field,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff no_calls ..)]
  unfold putField
  cases Objects.set plain.calls h self (key name) v (.object self) h.nodes.length with
  | none => rfl
  | some r => rcases r with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def bump (name : String) : Code Unit :=
  .read fun h => fetch (ObjectBox.lookup h name) fun
    | .primitive (.number n) =>
      fetch (Compound.ArithmeticNumber.sum n (.ofNat 1)) fun x =>
        .write (put h name (.primitive (.number x))) (.done ())
    | _ => .blocked "non-numeric counter"

theorem bump_effect (name h) :
    effect (bump name) h = (increment h name).map (fun t => ((),t)) := by
  rw [bump,effect,increment]
  cases ObjectBox.lookup h name with
  | none => rfl
  | some v =>
    cases v with
    | primitive d =>
      cases d with
      | number n =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases Compound.ArithmeticNumber.sum n (.ofNat 1) <;> rfl
      | _ => rfl
    | _ => rfl

def remember (self : ObjectId) (keep : Bool) : Code Unit :=
  if keep then .read fun h =>
    insist (ObjectBox.lookup h "that").isSome (.write (put h "that" (.object self)) (.done ()))
  else .done ()

theorem remember_effect (self keep h) :
    effect (remember self keep) h = (rememberThis h self keep).map (fun t => ((),t)) := by
  cases keep
  · rfl
  change effect (.read _) h = _
  rw [effect,rememberThis,ite_eq_left rfl]
  cases (ObjectBox.lookup h "that").isSome <;> rfl

def storeArgs (self : ObjectId) (args : List V) (keep : Bool) : Code Unit :=
  (remember self keep).bind fun _ =>
    .read fun h =>
    insist (ObjectBox.lookup h "args").isSome <|
      (make (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype args)).bind fun id =>
        .read fun t => .write (put t "args" (.object id)) (.done ())

theorem args_effect (self args keep h) :
    effect (storeArgs self args keep) h =
      (capture h self args keep).map (fun t => ((),t)) := by
  rw [storeArgs,sequence,remember_effect,capture]
  cases rememberThis h self keep with
  | none => rfl
  | some t =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases (ObjectBox.lookup t "args").isSome <;> rfl

end JsProof.Test262.ClassDefault.DefaultFlow
