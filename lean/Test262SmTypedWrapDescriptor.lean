import Test262SmTypedWrapRead
import Test262BufferMetaRealm
import Test262IntrinsicOwnMaterialize
import ObjectDefineProperty

/-!
FromPropertyDescriptor, two concrete ToPropertyDescriptor operations and exact restoration, including the original configurable flag, getter identity, absent setter and property order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWrap
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open GeneratorMeta (fn)
open IntrinsicOwn (getOwnDescriptor materialize Fresh)
open BufferMeta (species ctor getter)
open Objects.Properties (defineProperty)
namespace Attributes

def original := Descriptor.accessor (some getter) none false true

def initial := (BufferMeta.initial false).heap
def snapshot := (initial.allocate (materialize 0 original)).2
def method := fn 1 "get" 0

def withMethod := (snapshot.allocate method).2
def literal : Objects.Object := {prototype:=some 0, properties:=[(key "get",.fresh (.object 6))]}
def stable := (withMethod.allocate literal).2

def holder := fn 1 "ArrayBuffer" 1 [(species,original)]
def poisoned := stable.setNode ctor (holder.put species (.accessor (some 6) none false true))
def hook : Objects.Properties.Hooks Unit := ⟨deny,fun _ i => decide (i = getter ∨ i = 6)⟩

def replace (h : Store) (i : Nat) :=
  defineProperty .object hook h 3 (.object ctor) species (.object i)

def fail (msg : Text) : Calls Unit := fun f self args h =>
  if f = 6 ∧ self = .object ctor ∧ args = [] then
    let (j,t) := h.allocate (SmTypedClone.thrown msg)
    (.throwValue (.object j),t)
  else BufferMeta.invoke f self args h

def Blocked (msg : Text) :=
  Get (fail msg) poisoned ctor species (.object ctor) 1
    (.throwValue (.object poisoned.nodes.length),
      (poisoned.allocate (SmTypedClone.thrown msg)).2)

structure Saved : Prop where
  own : initial.node ctor = some holder
  speciesKey : holder.own species = some original
  get : getOwnDescriptor initial ctor 0 species = some (.normal (.object 5),snapshot)
  fresh : Fresh initial snapshot 0 5 original
  retained : stable.node 5 = some (materialize 0 original)
  call : stable.node 6 = some method
  mod : stable.node 7 = some literal

theorem saved : Saved := ⟨rfl,rfl,rfl,IntrinsicOwn.created _ _ _,rfl,rfl,rfl⟩

def Switched (h : Store) (i : Nat) (t : Store) :=
  replace h i = some (.normal (.object ctor),t)

theorem applied {h i t} (ok : Switched h i t) :
    ∃ d u before after, Objects.Properties.toDescriptor hook h 3 (.object i) =
        some (.normal d,u) ∧ d.valid = true ∧ (u : Store).node ctor = some before ∧
      Objects.Properties.Applied before species d after ∧ t.node ctor = some after ∧
      t = u.setNode ctor after :=
  Objects.Properties.successful_definition ok

structure Cycle (msg : Text) : Prop where
  enter : Switched stable 7 poisoned
  installed : poisoned.node ctor = some (holder.put species (.accessor (some 6) none false true))
  wouldThrow : Blocked msg
  restore : Switched poisoned 5 stable
  read : ∀ v, Get (fail msg) stable ctor species v 1 (.normal v,stable)

theorem cycle (msg : Text) : Cycle msg := by
  refine ⟨rfl,rfl,?_,rfl,?_⟩
  · exact get_iff.mpr rfl
  · intro v
    exact get_iff.mpr rfl

end Attributes

end JsProof.Test262.SmTypedWrap
