import FlowClassBoxRead

/-! Object literals fold fields in source order and allocate once.
    Array allocation also records the new identity in the realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def dataFields (o : Object) : List (Key × V) → Code Object
  | [] => .done o
  | (k,v) :: rest => .read fun _ => dataFields (o.put k (.fresh v)) rest

theorem fields_effect (o fields h) :
    effect (dataFields o fields) h =
      some (fields.foldl (fun t p => t.put p.1 (.fresh p.2)) o,h) := by
  induction fields generalizing o with
  | nil => rfl
  | cons p fields ih => cases p; exact ih _

def record (fields : List (Key × V)) : Code V :=
  (dataFields {prototype := some Brand.ordinary.prototype} fields).bind fun o =>
  (emit (fun h => h.allocate o)).bind fun id => .done (.object id)

theorem record_effect (fields h) :
    effect (record fields) h = some (literalObject h fields) := by
  rw [record,sequence,fields_effect]
  rfl

def register (o : Object) : Code V :=
  (emit (fun h => h.allocate o)).bind fun id =>
  .read fun h => .write {h with extra := {h.extra with arrays := id :: h.extra.arrays}}
    (.done (.object id))

def array (items : List V) : Code V :=
  fetch (Arrays.literal (some Brand.array.prototype) (items.map some)) register

theorem array_effect (items h) : effect (array items) h = literalArray h items := by
  rw [array,literalArray]
  cases Arrays.literal (some Brand.array.prototype) (items.map some) <;> rfl

end JsProof.Test262.ObjectBox.BoxFlow
