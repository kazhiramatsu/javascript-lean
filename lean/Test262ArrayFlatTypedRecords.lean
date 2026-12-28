import Test262ArrayFlatTypedDirect

/-!
The three non-array values retain distinct identities. Their methods
are installed but no ToPrimitive or length operation is required on
a returned non-array value. The final getter returns its own receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

open ArrayFlatLike (poison)
open Objects.ArrayFlat (Executes invoke invoke_iff)

structure Frame where
  first : Nat
  typed : Nat
  last : Nat

def Frame.resolve (f : Frame) (id : Nat) : Ref → V
  | .first => .object f.first
  | .typed => .object f.typed
  | .last => .object f.last
  | .self => .object id

def Frame.triple (f : Frame) : List V := [.object f.first,.object f.typed,.object f.last]

def Nested.firstRecord (p : Nested) (method : Nat) :=
  let o := plain.put lengthKey (.fresh (num p.size))
  let o := o.put (indexKey 0) (.fresh (.primitive (.text p.text)))
  o.put Conversion.toStringKey (.fresh (.object method))

def lastRecord (method : Nat) :=
  let o := plain.put lengthKey (.accessor (some poison) none true true)
  o.put Conversion.toStringKey (.fresh (.object method))

def Nested.setup (p : Nested) : Option (Frame × Memory) := do
  let (m,u) := initial.allocate ArrayAt.fn
  let (i,g) := u.allocate (p.firstRecord m)
  let (v,t) ← allocate g p.input
  let (n,w) := t.allocate ArrayAt.fn
  let (j,z) := w.allocate (lastRecord n)
  return (⟨i,v,j⟩,z)

def Nested.Setup (p : Nested) (f : Frame) (z : Memory) :=
  ∃ m u g t n w, initial.allocate ArrayAt.fn = (m,u) ∧
    u.allocate (p.firstRecord m) = (f.first,g) ∧
    Allocated g p.input f.typed t ∧ t.allocate ArrayAt.fn = (n,w) ∧
    w.allocate (lastRecord n) = (f.last,z)

theorem setup_ok {p : Nested} {f h} (ok : p.setup = some (f,h)) : p.Setup f h := by
  obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,_,_,_,_,rfl,rfl,allocated made,rfl,rfl⟩

def Frame.outer (f : Frame) (n getter showId : Nat) :=
  let o := plain.put lengthKey (.fresh (num n))
  let o := o.put (indexKey 0) (.fresh (.object f.first))
  let o := o.put (indexKey 1) (.fresh (.object f.typed))
  let o := o.put (indexKey 2) (.fresh (.object f.last))
  let o := o.put (indexKey 3) (.accessor (some getter) none true true)
  o.put Conversion.toStringKey (.fresh (.object showId))

def Frame.wrap (f : Frame) (n : Nat) (h : Memory) :=
  let (r,t) := h.allocate ArrayAt.fn
  let (s,u) := t.allocate ArrayAt.fn
  let (i,z) := u.allocate (f.outer n r s)
  (i,r,z)

def Nested.ordinary (p : Nested) (f : Frame) : Calls State :=
  fun fn self args h =>
    if fn = ArrayFlatLike.poison ∧ self = .object f.last ∧ args = [] then
      (.throwValue (.primitive (.text p.poison)),h)
    else if self = .object f.typed ∧ fn = lengthFn ∧ args = [] then
      (.normal (num p.input.cells.length),h)
    else IteratorCells.invoke fn self args h

def Nested.calls (p : Nested) (f : Frame) (id getter : Nat) : Calls State :=
  fun fn self args h =>
    if fn = getter ∧ self = .object id ∧ args = [] then (.normal (.object id),h)
    else p.ordinary f fn self args h

theorem self_get (p : Nested) (f : Frame) (id g : Nat) (h : Memory) :
    p.calls f id g g (.object id) [] h = (.normal (.object id),h) := by
  rw [Nested.calls,ite_eq_left ⟨rfl,rfl,rfl⟩]

theorem denied (p : Nested) (f : Frame) {id g} (different : g ≠ poison) (h : Memory) :
    p.calls f id g poison (.object f.last) [] h =
      (.throwValue (.primitive (.text p.poison)),h) := by
  rw [Nested.calls,ite_eq_right (fun hit => different hit.1.symm),Nested.ordinary,ite_eq_left ⟨rfl,rfl,rfl⟩]

def Nested.ops (p : Nested) (f : Frame) (id g : Nat) :=
  engine (ArraySearch.ordinary (p.calls f id g) ArrayBorrow.box ArrayFlat.convert) mapped

def Nested.basic (p : Nested) (f : Frame) :=
  engine (ArraySearch.ordinary (p.ordinary f) ArrayBorrow.box ArrayFlat.convert) mapped

def Nested.original (p : Nested) (f : Frame) (h : Memory) : Option Memory := do
  let (.object i,u) ← ArrayFlat.build h f.triple | none
  guard (checkedField u i (key "flatMap") (.object (ArrayFlat.fn true)))
  let (.normal (.object j),t) ← invoke (p.basic f) 32 1 u (request i) | none
  guard (decide (t.extra.bad = false))
  guard (ArrayFlat.compare t (.object j) (.object i))
  guard (decide (j ≠ i))
  return t

def Nested.Original (p : Nested) (f : Frame) (h t : Memory) :=
  ∃ i u j, ArrayFlat.build h f.triple = some (.object i,u) ∧
    Reads u i (key "flatMap") (.object (ArrayFlat.fn true)) ∧
    Executes (p.basic f) 32 1 u (request i) (.normal (.object j),t) ∧
    t.extra.bad = false ∧ ArrayFlat.EqualElements t (.object j) (.object i) ∧ j ≠ i

theorem original_ok {p : Nested} {f h t} (ok : p.original f h = some t) : p.Original f h t := by
  obtain ⟨⟨obj,u⟩,built,ok⟩ := unpack ok
  cases obj with
  | object i =>
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
    cases status with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨_,good,ok⟩ := unpack ok
        obtain ⟨_,equal,ok⟩ := unpack ok
        obtain ⟨_,new,ok⟩ := unpack ok
        cases ok
        exact ⟨i,u,j,built,checked_get (guarded method),invoke_iff.mp ran,
          of_decide_eq_true (guarded good),ArrayFlat.compared (guarded equal),
          of_decide_eq_true (guarded new)⟩
      | _ => cases ok
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayFlatTyped
