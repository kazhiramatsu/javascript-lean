import FlowClassProcess
import FlowClassHeritageBuild
import FlowClassBoxRead
import Test262ClassFieldValue

/-! The heap belongs to the same state as private slots and function
    captures. Inner heap programs can mutate the heap without replacing
    either side table. Allocating and recording a closure are two steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldValue.ValueFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Values (Datum Text)
open ObjectBox (World)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (noCalls no_calls)
open Flow.Linear (Cell isolate isolate_eq)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code State

def heap : Cell State World where
  get := State.heap
  put s h := {s with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def read (id : ObjectId) (name : String) : Code V :=
  heap.embed (ObjectBox.BoxFlow.load id (key name))

theorem read_effect (id name s) :
    effect (read id name) s = (ObjectBox.read s.heap id (key name)).map fun v => (v,s) := by
  rw [read,Cell.embedded,ObjectBox.BoxFlow.load_effect]
  change ((ObjectBox.read s.heap id (key name)).map _).map _ = _
  cases ObjectBox.read s.heap id (key name) <;> rfl

def closure (stat hidden : Bool) (self : ObjectId) (name : String) (f : Function) : Code V :=
  .read fun s =>
  let saved := capture s stat self f
  (heap.embed (emit (fun h : World => h.allocate (f.object hidden name)))).bind fun id =>
  .read fun t =>
  .write {t with closures := (id,saved)::t.closures} (.done (.object id))

theorem closure_effect (stat hidden self name f s) :
    effect (closure stat hidden self name f) s = some (spawn s stat hidden self name f) := by rfl

def define (id : ObjectId) (name : String) (d : Descriptor) : Code Unit :=
  heap.embed (ClassBuild.BuildFlow.define id (key name) d)

theorem define_effect (id name d s) :
    effect (define id name d) s = (definePublic s id name d).map receipt := by
  rw [define,Cell.embedded,ClassBuild.BuildFlow.define_effect,definePublic]
  dsimp only [heap]
  cases ClassBuild.define s.heap id (key name) d <;> rfl

def write (hidden : Bool) (id : ObjectId) (name : String) (v : V) : Code Unit :=
  if hidden then .read fun s =>
    let a : Classes.Address := ⟨id,s.cls.ctor,name⟩
    match s.slot a with
    | none => .write {s with privateData := (a,v)::s.privateData} (.done ())
    | some _ => .blocked "duplicate private field"
  else define id name (.fresh v)

theorem write_effect (hidden id name v s) :
    effect (write hidden id name v) s =
      (ClassFieldValue.write s hidden id name v).map receipt := by
  cases hidden with
  | false => exact define_effect ..
  | true =>
    dsimp only [write,ClassFieldValue.write,State.insert]
    rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),effect]
    cases s.slot ⟨id,s.cls.ctor,name⟩ <;> rfl

end JsProof.Test262.ClassFieldValue.ValueFlow
