import Test262IteratorResizeSliceWrites

/-!
ECMA-262 (2025) §23.1.3.28. Use the borrowed Array algorithm, not
TypedArray.prototype.slice. A missing end and an explicit start have
distinct preparation paths. The destination is a normal fresh Array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)

structure Input where
  view : Region
  source : Buffer
  edit : Option Edit

def Input.plan (c : Input) : Plan :=
  ⟨c.source,c.view,c.edit.map (fun x => ⟨1,x.size⟩)⟩

def Input.next (c : Input) : Buffer := c.plan.resized

def reset (h : Memory) : Memory := {h with extra:={h.extra with resized:=false}}

def Input.convert (c : Input) (h : Memory) (x : V) :
    Option (Outcome State ArraySearch.Offset) :=
  match x with
  | .primitive .undef => some (.normal (.natural 0),h)
  | .primitive (.number k) => some (.normal (ArraySearch.truncate k),h)
  | .object _ => c.edit.bind (fun a => a.convert h x)
  | _ => none

def finish (h : Memory) (i : ObjectId) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (decide (k = lengthKey))
  let .primitive (.number n) := v | none
  ArrayFrom.arrayLength h i (← Arrays.asLength n)

def Input.ops (c : Input) (big : Bool) : ArrayEdit.Ops State where
  base := {IteratorResizeCallback.base c.plan big with convert:=c.convert}
  allocate := ArraySpecies.create IteratorResizeCallback.species
  create := ArrayFrom.arrayDefine
  put := finish
  erase _ _ _ := none

def request (args : List V) : ArrayUpdate.Request := ⟨.cut .slice,.object owner,args⟩

def Query.args (q : Query) : List V :=
  match q.first with
  | none => [.object argument]
  | some x => [.primitive (.number x),.object argument]

def Input.run (a : Input) (big : Bool) (h : Memory) (args : List V) :=
  ArrayUpdate.invoke (a.ops big) (reset h) (request args) 9

variable {a : Input} {e : Element} {le : Bool} {h : Memory} {b : Block} {k : Nat}

theorem allocated (a : Input) (big : Bool) (h : Memory) (n : Nat) :
    (a.ops big).allocate h owner n =
      ArrayFrom.arrayTarget IteratorIndexed.arrayProto h (some n) :=
  IteratorResizeCallback.allocated h n

theorem length (original : Image e le a.source b) (h : Memory) :
    (a.ops (format e).big).base.get (reset h) owner lengthKey =
      some (.normal (ArrayFrom.index ((a.view.record e b).length.getD 0)),reset h) := by
  rw [IteratorResizeCallback.length_read original]
  rfl

theorem probe (image : Image e le (a.plan.atState h.extra) b) (small : k < Arrays.maxLength) :
    ArrayEdit.probe (a.ops (format e).big) h owner k =
      some (.normal (concrete a.view e le b k),h) :=
  IteratorResizeCallback.exact_read (p:=a.plan) .map image small

theorem skipped (image : Image e le (a.plan.atState h.extra) b) (small : k < Arrays.maxLength)
    (gone : ¬ k < (a.view.record e b).length.getD 0) (t j : Nat) :
    ArrayEdit.Action.perform (a.ops (format e).big) h (.copy owner t k j) =
      some (.normal (),h) := by
  apply ArrayEdit.copy_hole
  rw [probe image small,IteratorResizeCallback.concrete,IteratorResizeCallback.live,
    decide_eq_false gone]
  rfl

theorem copied (image : Image e le (a.plan.atState h.extra) b) (small : k < Arrays.maxLength)
    (live : k < (a.view.record e b).length.getD 0) (t j : Nat) :
    ArrayEdit.Action.perform (a.ops (format e).big) h (.copy owner t k j) =
      ArrayFrom.arrayDefine h t j (ForOf.Resize.load e le (a.view.offset+k) b) := by
  apply ArrayEdit.copy_value
  rw [probe image small,IteratorResizeCallback.concrete,IteratorResizeCallback.live,
    decide_eq_true live]
  rfl
end JsProof.Test262.IteratorResizeSlice
