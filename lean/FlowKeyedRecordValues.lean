import FlowKeyedRecordFields

/-!
Lift collection constructors through the data component, leaving
the set-like class and instance registry intact. The record field
initializers do not install internal Set slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


def allocate (o : Object) (shape : KeyedRecord.Shape) : Plan V :=
  .read fun s =>
    let (i,h) := s.heap.allocate o
    .write (s.update h) ((install i shape).bind fun _ => .done (.object i))

theorem allocate_eq (o : Object) (sh : KeyedRecord.Shape) (s : KeyedRecord.State) :
    effect (allocate o sh) s = make s o sh := by
  rw [allocate,effect]
  dsimp only
  rw [effect,resume,install_eq];rfl

theorem no_brand {o : Object} (made : Trace (allocate o sh) s v t) :
    t.data.tables = s.data.tables := by
  rw [Trace,trace_iff,allocate_eq] at made
  exact (make_iff.mp made).table

def literal (input : Input) : Plan V :=
  .read fun s =>
  match input with
  | .ordinary v => .done (.primitive v)
  | .object =>
    let (id,h) := s.heap.allocate KeyedTable.object
    .write (s.update h) (.done (.object id))
  | .coercion d =>
    let (fn,h) := ObjectBox.generated s.heap (.primitive d)
    let (v,h) := ObjectBox.literalObject h [(Conversion.valueOfKey,fn)]
    .write (s.update h) (.done v)

theorem literal_eq (rhs : Input) (s : KeyedRecord.State) :
    effect (literal rhs) s = some (input s rhs) := by cases rhs <;> rfl

def write (x : String) (k : KeyedRecord.Property) (v : Input) : Plan Unit :=
  .read fun s =>
    fetch (KeyedTable.bound s.data x) fun i =>
    insist (s.shapes.contains i) <|
      (literal v).bind fun rhs => assign i k.key rhs

theorem write_eq (x : String) (k : KeyedRecord.Property) (v : Input) (s : KeyedRecord.State) :
    store (write x k v) s = KeyedRecord.write s x k v := by
  rw [write,store_read,store_fetch,KeyedRecord.write]
  apply continue_eq
  intro id
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_bind,literal_eq]
  exact assign_eq ..

def value : KeyedRecord.Expr → Plan V
  | .literal v => data.lift id (KeyedTableComposition.atom v)
  | .array vs => data.lift id (KeyedTableComposition.literalArray (vs.map Value.primitive))
  | .collection b init => data.lift id (KeyedTableComposition.constructPlan (.direct b) init)
  | .record shape => allocate KeyedTable.object shape
  | .construct => .read fun s =>
    fetch s.classInfo fun pair =>
    fetch (KeyedTable.verifyRead s.heap pair.2.ctor (key "prototype") (.object pair.2.prototype)) fun _ =>
      allocate (Boxing.blank pair.2.prototype) pair.1

theorem lifted {A : Type} (x : KeyedTableComposition.Plan A) (s : KeyedRecord.State) :
    effect (data.lift id x) s = do
      let (v,t) ← effect x s.data
      return (v,{s with data := t}) := by
  rw [lift_eq]
  change (effect x s.data).map _ = _
  cases effect x s.data with
  | none => rfl
  | some pair => cases pair;rfl

theorem value_eq (e : KeyedRecord.Expr) (s : KeyedRecord.State) :
    effect (value e) s = eval s e := by
  cases e with
  | literal => rw [value,lifted,KeyedTableComposition.atom_eq,eval]
  | array => rw [value,lifted,KeyedTableComposition.literal_eq,eval]
  | collection => rw [value,lifted,KeyedTableComposition.construct_eq,eval]
  | record => exact allocate_eq ..
  | construct =>
    rw [value,effect,Flow.Linear.lookup,eval]
    apply continue_eq
    rintro ⟨shape,cls⟩
    rw [Flow.Linear.lookup]
    apply continue_eq;intro _;exact allocate_eq ..

theorem evaluated : Trace (value e) s v t ↔ Evaluated s v t e := by
  rw [Trace,trace_iff,value_eq,eval_iff]

end JsProof.Test262.KeyedRecordComposition
