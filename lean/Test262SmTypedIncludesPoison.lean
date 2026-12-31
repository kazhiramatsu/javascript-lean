import Test262SmTypedIncludesMethod

/-!
Install the own length shadow with DefineProperty and compare genuine indexed memory with a hostile ordinary getter. Receiver identities are projected onto a fresh local store without changing the backing bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedMethods
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedShadow (slot holder shadow hooks)
open SmTypedPoisonBuffer (trap)

-- The same descriptor, receiver and getter as the length shadow tests.
-- Allocate a fresh Error on a read. Each receiver has its own heap.
def lengthStore (o : Objects.Object) : Store :=
  let blank : Objects.Object := {}
  let inherited : Objects.Object :=
    {prototype:=some 0,properties:=[(slot,.accessor (some 7) none false true)]}
  let top := [blank,inherited,{prototype:=some 1}, SmTypedShadow.Mask.fields .poison,
    fn 0 "" 0,fn 4 "get" 0,{prototype:=some 0},fn 4 "get length" 0]
  ⟨top ++ List.replicate 58 blank ++ [{prototype:=some 0},o],()⟩

def plain := lengthStore holder
def installed := lengthStore (shadow .poison)

structure Trap : Prop where
  route : TypedArrayIndex.Classified slot .ordinary
  reader : plain.node 5 = some (fn 4 "get" 0)
  parent : plain.node 6 = some {prototype:=some 0}
  descriptor : Objects.Properties.toDescriptor hooks plain 2 (.object 3) =
    some (.normal (SmTypedShadow.Mask.requested .poison),plain)
  install : Objects.Properties.defineProperty .object hooks plain 2 target slot (.object 3) =
    some (.normal target,installed)
  current : installed.node targetId = some (shadow .poison)
  getter : (shadow .poison).own slot = some (.accessor (some 5) none false false)

theorem trapped : Trap :=
  ⟨(SmTypedShadow.defined .poison).ordinary,rfl,rfl,rfl,rfl,rfl,rfl⟩

def snapshot (c : Ctor) (a : Input) (le : Bool) (t : Bytes) : Snapshot :=
  ⟨{source c a.values with id:=targetId},le,t⟩

theorem poison (c : Ctor) (a : Input) (le : Bool) (t : Bytes) (msg : Text) :
    TypedArrayIndex.fetch (trap msg) (snapshot c a le t) installed slot target 1 =
      some (.throwValue (.object installed.nodes.length),
        (installed.allocate (SmTypedClone.thrown msg)).2) := by
  rw [TypedArrayIndex.ordinary_fetch trapped.route]
  rfl

theorem memory (made : Created c a) (image : Backed c a le h t) :
    TypedSearch.Stored (snapshot c a le t) a.values := by
  refine ⟨made.returned.size,fun i x hit => ?_⟩
  have read := image.stored i x hit
  rw [Nat.zero_add] at read
  exact read

structure Ready (c : Ctor) (a : Input) : Prop where
  made : Created c a
  small : a.values.length ≤ 4096
  indexed : ∀ le, ∃ h t, Backed c a le h t ∧ TypedSearch.Stored (snapshot c a le t) a.values

theorem ready (mem : c ∈ roster .any) (ok : Checked a) : Ready c a := by
  have init := created mem ok
  refine ⟨init,?_,fun le => ?_⟩
  · rw [Input.length]; exact Nat.le_trans ok.size (by decide)
  · obtain ⟨h,t,image⟩ := init.backed le
    exact ⟨h,t,image,memory init image⟩

end JsProof.Test262.SmTypedMethods
