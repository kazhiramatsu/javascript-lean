import FlowClassCommandGuard
import FlowClassCreateFile
import FlowClassBoxFunctions
import FlowLinearIsolate
import Test262ObjectCreateTail

/-! Share nodes with ObjectBox.push. Restore the outer environment
    without undoing the array update. The source itself cannot be the
    buffer being extended. -/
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

def find (x : String) : Code ObjectId :=
  (ObjectCreate.CreateFlow.base (.slot x)).bind fun i =>
  .read fun h =>
  fetch (h.node i) fun a =>
  insist (decide (a.prototype = some ObjectBox.Brand.array.prototype)) <|
  insist (Arrays.lengthOf a).isSome (.done i)

theorem found_buffer (x h) : Reads h (find x) (buffer h x) := by
  rw [Reads,find,sequence,ObjectCreate.CreateFlow.base_effect,buffer]
  cases address h (.slot x) with
  | none => rfl
  | some i =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
    cases h.node i with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_some]
      cases decide (o.prototype = some ObjectBox.Brand.array.prototype) <;>
        cases (Arrays.lengthOf o).isSome <;> rfl

def push (arr : ObjectId) (x : String) (name : Text) : Code Unit :=
  .read fun h =>
  (isolate (projected h arr) (ObjectBox.BoxFlow.push x (.primitive (.text name)))).bind fun r =>
  .write ⟨r.2.nodes,h.extra⟩ (.done ())

theorem pushed_nodes (arr x name h) :
    effect (push arr x name) h =
      (do
        let t ← ObjectBox.push (projected h arr) x (.primitive (.text name))
        return (⟨t.nodes,h.extra⟩ : World)).map receipt := by
  rw [push,effect,sequence,Flow.Linear.isolate_eq,ObjectBox.BoxFlow.push_effect]
  cases ObjectBox.push (projected h arr) x (.primitive (.text name)) <;> rfl

def save (src : ObjectId) (buf : String) (name : Text) : Code Unit :=
  (find buf).bind fun arr =>
  insist (decide (src ≠ arr)) (push arr buf name)

theorem save_effect (src buf name h) :
    effect (save src buf name) h = (saved h src buf name).map receipt := by
  rw [save,saved]
  apply after (found_buffer buf h)
  intro arr
  apply allow
  intro _
  exact pushed_nodes _ _ _ _

end JsProof.Test262.ObjectCreateTail.TailFlow
