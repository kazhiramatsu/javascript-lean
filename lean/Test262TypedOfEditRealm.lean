import Test262TypedOfEditRead
import Test262TypedStaticEditConvert

/-!
The returned view is a length-tracking Int8Array. Two different
ordinary objects have their own valueOf methods, both reached by
ordinary property lookup. Static.of and Function.prototype.call
are inherited. Any unexpected invocation poisons the trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOfEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Capacity)
open TypedStaticEdit (Image Painted Edited fresh)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open KeyedTable.Read (take Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (ordinary)
open TypedStaticGate.Id (ctor typed ofFn)
open TypedFromEdit (Memory State Config Event emit unsupported saved)

def q : Config := ⟨.array,[],none,none⟩
def Program.zero (p : Program) : Image := fresh p.start p.maximum
def one := TypedFromEdit.concreteParent+1
def two := one + 1
def firstFn := two + 1
def secondFn := firstFn + 1
def object (fn : ObjectId) := ordinary.put Conversion.valueOfKey (.fresh (.object fn))

def initial (p : Program) : Memory :=
  let h := TypedFromEdit.initial q p.zero (fresh 0 0)
  let xs := h.nodes.set ofFn {prototype:=some TypedFromEdit.functionParent}
  {h with nodes:=xs ++ [object firstFn,object secondFn,ordinary,ordinary]}

def change (e : Effect) (h : Memory) : Option (Outcome State V) := do
  let a ← h.extra.dest.edit (some e.size)
  return (.normal (number e.value),emit {h with extra:={h.extra with dest:=a}}
    (.edited (some e.size)))

theorem changes {e : Effect} {h g : Memory} {r}
    (ok : change e h = some (r,g)) :
    r = .normal (number e.value) ∧ Edited h.extra.dest (some e.size) g.extra.dest ∧
    g.extra.events = .edited (some e.size)::h.extra.events := by
  obtain ⟨_,edited,done⟩ := unpack ok
  cases done
  exact ⟨rfl,TypedStaticEdit.edited edited,rfl⟩

def callback (p : Program) : Calls State := fun f self args h =>
  if f = firstFn ∧ self = .object one ∧ args = [] then
    (change p.first h).getD (unsupported h)
  else if f = secondFn ∧ self = .object two ∧ args = [] then
    (change p.second h).getD (unsupported h)
  else unsupported h

def methods (p : Program) : TypedStaticEdit.Methods where
  get h i k := get (callback p) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object firstFn ∨ v = .object secondFn)
  call h f self args := match f with
    | .object i => some (callback p i self args h)
    | _ => none

def ops (p : Program) (le : Bool) : Ops State :=
  {TypedFromEdit.ops q le with
   put:=TypedStaticEdit.put (methods p) (q.layout le)}

theorem written {p le h id k x r t}
    (ok : (ops p le).put h id k x = some (r,t)) :
    TypedStaticEdit.Committed (methods p) (q.layout le) h id k x r t :=
  TypedStaticEdit.committed rfl ok

def context (p : Program) : Context :=
  ⟨.object ctor,.ofItems [.object one,.object two,number p.third]⟩

def invoke (p : Program) (le : Bool) :=
  run (context p) (ops p le) 30 (initial p) .start

def Method (p : Program) := ∀ (fn : Calls State),
  let h := initial p
  Get fn h typed (key "of") (.object typed) h.nodes.length (.normal (.object ofFn),h) ∧
  Get fn h ofFn (key "call") (.object ofFn) h.nodes.length
    (.normal (.object TypedFromEdit.fromCall),h) ∧
  Get fn h one Conversion.valueOfKey (.object one) h.nodes.length (.normal (.object firstFn),h) ∧
  Get fn h two Conversion.valueOfKey (.object two) h.nodes.length (.normal (.object secondFn),h)

theorem method (p : Program) : Method p :=
  fun _ => ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def Program.region (p : Program) : TypedArrays.Region.Input Unit :=
  ⟨.int8,0,false,fun h => (.ok 0,h),none,fun _ => .live p.start⟩

def Created (p : Program) :=
  TypedArrays.Region.Constructed p.region q.target ()
    (.ok (p.zero.snap (q.layout false)).record,())

theorem created (p : Program) : Created p :=
  .aligned (start:=0) rfl (Nat.zero_mod _)
    (.omitted rfl (.success rfl (.auto rfl (Nat.zero_le _))))
end JsProof.Test262.TypedOfEdit
