import Test262SmTypedAcrossWrapper

/-!
A common memory projection per iteration. The foreign copy consumes the very same donor after the local copy. Both result views, the temporary native view of a wrapper, and the donor use distinct backing storage where newly allocated.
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
open TypedArrays.Copy (plan Route)
open SmTypedClone (record)

def Frame (b : Witness) (h t : Bytes) :=
  ∀ id, id ≠ b.view.buffer → ∀ pos, t id pos = h id pos

theorem writes_frame {w le i xs h t} (done : Filled w le i xs h t) : Frame w h t := by
  induction done with
  | nil => exact fun _ _ _ => rfl
  | cons _ _ put _ ih =>
    exact fun id apart k => (ih id apart k).trans (put.outside _ _ (.inl apart))

theorem Result.frame {a b share xs le h t} (ok : Result a b share xs le h t) : Frame b h t := by
  cases ok with
  | plain => exact fun _ _ _ => rfl
  | wrapped _ write => exact writes_frame write.fill

inductive Via (a b : Witness) (xs : Payload) (le : Bool) (h t : Bytes) : Prop where
  | copy : Path a b.view.element (.cloned xs.length) →
      Copied a b 0 xs.length xs.length h t → Via a b xs le h t
  | convert : Path a b.view.element (.converted xs.length) →
      Converted a b le 0 xs.length h t → Via a b xs le h t

structure Stored (a b : Witness) (xs : Payload) (le : Bool) (h t : Bytes) : Prop where
  origin : Holds a le h 0 xs
  apart : a.view.buffer ≠ b.view.buffer
  action : Via a b xs le h t
  frame : Frame b h t
  contents : Holds b le t 0 xs

theorem store {a : Witness} {e xs le h} (i : Nat)
    (live : Initialized e (.copy a) (geometry xs.length))
    (apart : a.view.buffer ≠ i+1) (cells : Holds a le h 0 xs)
    (valid : Exact e xs) : ∃ t, Stored a (view e xs.length i) xs le h t := by
  rcases TypedArrays.Copy.normal.mpr live with path | path
  · have op := TypedArrays.Copy.clone path i h
    exact ⟨_,cells,apart,.copy path op,fun _ d => op.separate d,SmTypedClone.raw cells op⟩
  · obtain ⟨t,steps⟩ := TypedArrayIndex.fill (w:=view e xs.length i) valid.1 le 0 h
    have writes := SmTypedClone.written apart cells valid.2 steps
    exact ⟨t,cells,apart,.convert path writes.1,writes_frame steps,SmTypedClone.observed steps⟩

def donorTag := destination
def temporary := donorTag+2
def sharedTag := temporary+2
def remote := sharedTag+2

def source (a : Ctor) (xs : Payload) :=
  finishAs a xs.length donorTag (record a.element xs)

def base (b : Ctor) (xs : Payload) := view b.element xs.length temporary
def localView (b : Ctor) (xs : Payload) := finishAs b xs.length sharedTag (base b xs)
def peer (b : Ctor) (xs : Payload) := view b.element xs.length remote

structure Separate (a b : Ctor) (xs : Payload) : Prop where
  step : (source a xs).view.buffer ≠ temporary+1
  wrap : (source a xs).view.buffer ≠ (localView b xs).view.buffer
  last : (source a xs).view.buffer ≠ remote+1
  earlier : (localView b xs).view.buffer ≠ remote+1

theorem apart (a b : Ctor) (xs : Payload) : Separate a b xs := by
  have src : (source a xs).view.buffer = if a.shared then donorTag+1 else TypedArrayStates.bufferId := by
    unfold source finishAs
    split <;> rfl
  have dst : (localView b xs).view.buffer = if b.shared then sharedTag+1 else temporary+1 := by
    unfold localView finishAs
    split <;> rfl
  constructor
  · rw [src]; split <;> decide
  · rw [src,dst]; split <;> split <;> decide
  · rw [src]; split <;> decide
  · rw [dst]; split <;> decide

structure Pair (a b : Ctor) (xs : Payload) (le : Bool) (h temp built t : Bytes) : Prop where
  primary : Stored (source a xs) (base b xs) xs le h temp
  wrapper : Result (base b xs) (localView b xs) b.shared xs le temp built
  foreign : Stored (source a xs) (peer b xs) xs le built t
  before : Holds (source a xs) le h 0 xs
  preserved : ∀ p, t (source a xs).view.buffer p = h (source a xs).view.buffer p
  first : Holds (localView b xs) le t 0 xs
  second : Holds (peer b xs) le t 0 xs

theorem pair {a b : Ctor} {xs le h} (live : Initialized b.element (.copy (source a xs))
    (geometry xs.length)) (valid : Exact b.element xs)
    (wrapped : Returned b xs sharedTag (base b xs))
    (cells : Holds (source a xs) le h 0 xs) :
    ∃ temp built t, Pair a b xs le h temp built t := by
  have different := apart a b xs
  obtain ⟨temp,left⟩ := store temporary live different.step cells valid
  obtain ⟨built,wrap⟩ := wrapped.bytes _ _ left.contents
  have fixed : ∀ p, built (source a xs).view.buffer p = h (source a xs).view.buffer p :=
    fun p => (wrap.frame _ different.wrap p).trans (left.frame _ different.step p)
  obtain ⟨t,right⟩ := store remote live different.last (SmTypedClone.kept cells fixed) valid
  exact ⟨temp,built,t,left,wrap,right,cells,
    fun p => (right.frame _ different.last p).trans (fixed p),
    SmTypedClone.kept wrap.contents.1 (right.frame _ different.earlier),right.contents⟩

end JsProof.Test262.SmTypedAcross
