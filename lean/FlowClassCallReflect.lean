import FlowClassCallEntry
import Test262SuperCallsForward

/-! Reflect.construct validates the pair of constructors, allocates the
    argument array, then inspects its length and each supported index
    in source order before passing control to the derived constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Objects

def array (vs : List V) : Code V :=
  fetch (Objects.Arrays.literal (some ObjectBox.Brand.array.prototype) (vs.map some)) fun o =>
    (make o).bind fun id =>
      .read fun h => .write {h with extra := {h.extra with arrays := id::h.extra.arrays}}
        (.done (.object id))

theorem array_effect (vs h) : effect (array vs) h = ObjectBox.literalArray h vs := by
  unfold array ObjectBox.literalArray
  cases Objects.Arrays.literal (some ObjectBox.Brand.array.prototype) (vs.map some) <;> rfl

def indices (id : ObjectId) : List V → Code Unit
  | [] => .done ()
  | [a,b,c] =>
    .read fun t =>
      insist (decide (ObjectBox.read t id (Assign.indexKey 0) = some a)) <|
      insist (decide (ObjectBox.read t id (Assign.indexKey 1) = some b)) <|
      insist (decide (ObjectBox.read t id (Assign.indexKey 2) = some c)) <|
        .done ()
  | _ => .blocked "unsupported outer arguments"

def forwardArray (vs : List V) : Code Unit :=
  match Constructors.reflectConstructGate .ordinary .ordinary with
  | .proceed =>
    (array vs).bind fun
      | .object id => .read fun t =>
        insist (decide (ObjectBox.read t id Assign.lengthKey = some (num vs.length)))
          (indices id vs)
      | _ => .blocked "expected argument array"
  | _ => .blocked "invalid constructor pair"

theorem forward_array (vs h) :
    effect (forwardArray vs) h = (reflect h vs).map (fun t => ((),t)) := by
  unfold forwardArray reflect
  rw [show Constructors.reflectConstructGate .ordinary .ordinary = .proceed from rfl]
  dsimp only
  rw [sequence,array_effect]
  cases ObjectBox.literalArray h vs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases v with
    | object id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect]
      cases decide (ObjectBox.read t id Assign.lengthKey = some (num vs.length))
      · rfl
      match vs with
      | [a,b,c] =>
        change effect (indices id [a,b,c]) t = _
        rw [indices,effect]
        dsimp only
        cases decide (ObjectBox.read t id (Assign.indexKey 0) = some a) <;>
          cases decide (ObjectBox.read t id (Assign.indexKey 1) = some b) <;>
          cases decide (ObjectBox.read t id (Assign.indexKey 2) = some c) <;> rfl
      | [] | [_] | [_,_] | _::_::_::_::_ => rfl
    | _ => rfl

end JsProof.Test262.SuperCalls.CallFlow
