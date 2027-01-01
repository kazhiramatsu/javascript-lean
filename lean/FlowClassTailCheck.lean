import FlowClassTailBuffer

/-! The postfix index yields the pre-increment value. Commit the
    updated local before reading the array element. A matching element
    short-circuits the own-property test. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreateTail.TailFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectCreate (World address evaluate assign hooks postInc record quietChain)
open ObjectCreate.CreateFlow (Code)
open Flow.Linear (effect machine sequence fetch insist isolate effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def compare (src : ObjectId) (name : Text) (expected : Bool) (item : V) : Code Unit :=
  .read fun t =>
  fetch (t.node src) fun obj =>
  let different := !ObjectBox.strict item (.primitive (.text name))
  let actual := different && (obj.own (.string name)).isSome
  insist (decide (actual = expected)) <|
  .write (record t (.same (flag actual) (flag expected))) (.done ())

theorem compared (src name expected item t) :
    effect (compare src name expected item) t =
      (do
        let obj ← t.node src
        let different := !ObjectBox.strict item (.primitive (.text name))
        let actual := different && (obj.own (.string name)).isSome
        guard (decide (actual = expected))
        return record t (.same (flag actual) (flag expected))).map receipt := by
  rw [compare,effect]
  apply found
  intro o
  apply allow
  exact fun _ => rfl

def checkAt (src arr : ObjectId) (name : Text) (expected : Bool) (pos : Nat) : Code Unit :=
  (ObjectCreate.CreateFlow.get arr (Assign.indexKey pos)).bind fun
    | .normal v => compare src name expected v
    | _ => .blocked "abrupt key buffer read"

theorem check_at (src arr name expected pos h) :
    effect (checkAt src arr name expected pos) h =
      (do
        let (.normal item,t) ← Objects.get hooks.call h arr (Assign.indexKey pos)
          (.object arr) h.nodes.length | none
        let obj ← t.node src
        let different := !ObjectBox.strict item (.primitive (.text name))
        let actual := different && (obj.own (.string name)).isSome
        guard (decide (actual = expected))
        return record t (.same (flag actual) (flag expected))).map receipt := by
  rw [checkAt,sequence,ObjectCreate.CreateFlow.get_effect]
  cases Objects.get hooks.call h arr (Assign.indexKey pos) (.object arr) h.nodes.length with
  | none => rfl
  | some p =>
    rcases p with ⟨res,t⟩
    cases res with
    | normal item => exact compared src name expected item t
    | _ => rfl

def check (src : ObjectId) (buf index : String) (expected : Bool)
    (position : Nat) (name : Text) : Code Unit :=
  (find buf).bind fun arr =>
  insist (decide (src ≠ arr)) <|
  .read fun h =>
  (ObjectCreate.CreateFlow.increment h.extra index).bind fun inc =>
  insist (decide (inc.1 = num position)) <|
  insist (decide (position < Arrays.maxLength)) <|
  .write {h with extra := inc.2} (checkAt src arr name expected position)

theorem check_effect (src buf index expected position name h) :
    effect (check src buf index expected position name) h =
      (checked h src buf index expected position name).map receipt := by
  rw [check,checked]
  apply after (found_buffer buf h)
  intro arr
  apply allow
  intro _
  rw [effect]
  apply after (ObjectCreate.CreateFlow.increment_effect h.extra index h)
  rintro ⟨old,next⟩
  apply allow
  intro _
  apply given
  intro _
  exact check_at src arr name expected position {h with extra := next}

end JsProof.Test262.ObjectCreateTail.TailFlow
