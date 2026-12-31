import Test262SmTypedAcrossView

/-!
Execution of the pinned shell helper. A wrapper reads its temporary view, constructs the final view via Reflect.construct and copies the exact number of cells in index order. In both byte orders, all reads survive the copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAcross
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


open SmTypedClone (Payload Accepted Holds Exact)
open TypedArrayStates (Layout inherited_getter)
open TypedArrayInstances (Getter)
open SmTypedShell (realm)

theorem offset (e : Element) (n : Nat) :
    TypedCtorNew.Access ⟨e,0,some n⟩ (n*e.bytes) .byteOffset (num 0) := by
  let l : Layout := ⟨e,0,some n⟩
  have zero : (l.record (.live (n*e.bytes))).byteOffset = 0 := by
    unfold Witness.byteOffset
    split <;> rfl
  have entered : TypedArrayBrands.enter (l.store (.live (n*e.bytes)))
      TypedArrayStates.target [] Getter.byteOffset.entry.route =
      some (.returned (TypedArrayBrands.number (l.record (.live (n*e.bytes))).byteOffset)) := rfl
  rw [zero] at entered
  exact inherited_getter (g:=.byteOffset) entered

-- Reading newTarget.prototype on the wrapper is separate from the
-- inherited typed getters, which observe the returned view's slots.
def graph (c : Ctor) := ((realm c).allocate {prototype:=some 9}).2

structure Instantiated (c : Ctor) : Prop where
  target : SmTypedShell.Bound c
  created : (realm c).node 15 = none
  current : (graph c).node 15 = some {prototype:=some 9}
  ordinary : ∀ r, Lineage.objectGet r (graph c) (.object 15) =
    some (.normal (.object 9),graph c)
  inherited : ∀ call : Calls Unit, Get call (graph c) 15 (key "constructor") (.object 15)
    2 (.normal (.object 10),graph c)

theorem instantiated (c : Ctor) : Instantiated c :=
  ⟨SmTypedShell.bound c,rfl,rfl,fun _ => rfl,fun _ => get_iff.mpr rfl⟩

def finishAs (c : Ctor) (n id : Nat) (a : Witness) :=
  if c.shared then view c.element n id else a

structure Written (a b : Witness) (xs : Payload) (le : Bool) (h t : Bytes) : Prop where
  reads : Holds a le h 0 xs
  fill : Filled b le 0 xs h t
  indexed : Converted a b le 0 xs.length h t
  distinct : a.view.buffer ≠ b.view.buffer
  preserved : ∀ p, t a.view.buffer p = h a.view.buffer p
  visible : Holds b le t 0 xs

inductive Result (a b : Witness) (share : Bool) (xs : Payload) (le : Bool)
    (h : Bytes) : Bytes → Prop where
  | plain : share = false → a = b → Holds a le h 0 xs → Result a b share xs le h h
  | wrapped : share = true → Written a b xs le h t → Result a b share xs le h t

theorem Result.contents {a b share xs le h t} (ok : Result a b share xs le h t) :
    Holds b le t 0 xs ∧ (∀ p, t a.view.buffer p = h a.view.buffer p) := by
  cases ok with
  | plain _ same data => cases same; exact ⟨data,fun _ => rfl⟩
  | wrapped _ write => exact ⟨write.visible,write.preserved⟩

structure Returned (c : Ctor) (xs : Payload) (id : Nat) (a : Witness) : Prop where
  ctor : Instantiated c
  base : Width c.element xs.length false
  offsetRead : TypedCtorNew.Access ⟨c.element,0,some xs.length⟩
    (xs.length*c.element.bytes) .byteOffset (num 0)
  shared : c.shared = true → Attached c.element xs.length id
  attach : c.shared = true → (finishAs c xs.length id a).view.buffer = id+1
  seen : Width c.element xs.length c.shared
  size : (finishAs c xs.length id a).length = some xs.length
  element : (finishAs c xs.length id a).view.element = c.element
  bytes : ∀ le h, Holds a le h 0 xs → ∃ t, Result a (finishAs c xs.length id a) c.shared xs le h t

theorem returned {c : Ctor} {xs : Payload} {a : Witness} {id : Nat} (accepted : Accepted xs)
    (member : c ∈ roster .any) (fit : Fits c.element xs.length)
    (size : a.length = some xs.length) (kind : a.view.element = c.element)
    (apart : a.view.buffer ≠ id+1) : Returned c xs id a := by
  have allocation := attach accepted.small fit id
  refine ⟨instantiated _,width fit false,offset _ _,fun _ => allocation,?_,width fit _,?_,?_,?_⟩
  · intro yes; rw [finishAs,yes]; rfl
  · unfold finishAs; split
    · exact allocation.length
    · exact size
  · unfold finishAs; split
    · rfl
    · exact kind
  · intro le h data
    cases share : c.shared with
    | false => exact ⟨h,.plain rfl (by rw [finishAs,share]; rfl) data⟩
    | true =>
      have cells := (accepted.every c.element (SmTypedClone.numeric member).1).lane
      let b := view c.element xs.length id
      obtain ⟨t,writes⟩ := TypedArrayIndex.fill (w:=b) cells.1 le 0 h
      obtain ⟨indexed,kept⟩ :=
        SmTypedClone.written (a:=a) (b:=b) apart data cells.2 writes
      rw [finishAs,share]
      exact ⟨t,.wrapped rfl ⟨data,writes,indexed,apart,kept,SmTypedClone.observed writes⟩⟩

end JsProof.Test262.SmTypedAcross
