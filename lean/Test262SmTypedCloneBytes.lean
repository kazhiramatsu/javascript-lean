import Test262TypedCtorCopyRun
import Test262SmTypedShell
import Test262SmTypedDetachInput

/-!
InitializeTypedArrayFromTypedArray on data that survives conversion exactly. Same-element copies preserve bytes including the source. Cross-element copies read the donor, encode and store each lane in order. No intervening getters or user callbacks occur.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedClone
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


abbrev Payload := List Datum

def Holds (w : Witness) (le : Bool) (h : Bytes) (i : Nat) (xs : Payload) :=
  ∀ j x, atIndex xs j = some x → readAt w le (i+j) h = .primitive x

def Exact (e : Element) (xs : Payload) :=
  xs.all (exactCell e) = true ∧ ∀ x ∈ xs, converted e x = .primitive x

theorem observed {w le i xs h k} (filled : Filled w le i xs h k) : Holds w le k i xs :=
  fun _ _ hit => filled.read hit

theorem kept {a : Witness} {le i h k xs}
    (read : Holds a le h i xs) (same : ∀ p, k a.view.buffer p = h a.view.buffer p) :
    Holds a le k i xs := by
  intro j x hit
  rw [← read _ _ hit,readAt,readAt,DataViews.Span.read,DataViews.Span.read]
  apply congrArg
  exact DataViews.pack_congr le (fun offset _ => same _)

theorem next {a le h i x xs} (done : Holds a le h i (x::xs)) :
    readAt a le i h = .primitive x ∧ Holds a le h (i+1) xs := by
  refine ⟨done 0 x rfl,?_⟩
  intro j v hv
  rw [Nat.succ_add,← Nat.add_succ]
  exact done (j+1) v hv

theorem written {a b le h t i xs} (apart : a.view.buffer ≠ b.view.buffer)
    (cells : Holds a le h i xs) (same : ∀ x ∈ xs, converted b.view.element x = .primitive x)
    (writes : Filled b le i xs h t) :
    Converted a b le i xs.length h t ∧ (∀ p, t a.view.buffer p = h a.view.buffer p) := by
  induction writes with
  | nil => exact ⟨.done,fun _ => rfl⟩
  | @cons x word nan i h k xs t encode _ put _ ih =>
    have preserved : ∀ p, k a.view.buffer p = h a.view.buffer p :=
      fun p => put.outside _ p (.inl apart)
    obtain ⟨here,rest⟩ := next cells
    obtain ⟨steps,unchanged⟩ := ih (kept rest preserved) (fun v hv => same v (.tail _ hv))
    rw [same x (.head _)] at encode
    exact ⟨.step here encode put steps,fun p => (unchanged p).trans (preserved p)⟩

theorem within {xs : Payload} {i x} (hit : atIndex xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih hit)

theorem raw {a b le h t xs} (cells : Holds a le h 0 xs)
    (done : Copied a b 0 xs.length xs.length h t) : Holds b le t 0 xs := by
  intro j x hit
  have transferred := done.lane le (within hit)
  rw [readAt,transferred,← done.same]
  have source := cells j x hit
  rw [Nat.zero_add] at source
  exact source

inductive Operation (a : Witness) (e : Element) (n : Nat) (le : Bool) (h t : Bytes) : Prop where
  | clone : Path a e (.cloned n) →
      Copied a (target e n destination) 0 n n h t → Operation a e n le h t
  | convert : Path a e (.converted n) →
      Converted a (target e n destination) le 0 n h t → Operation a e n le h t

structure BytesPost (a : Witness) (e : Element) (xs : Payload) (le : Bool) (h t : Bytes) : Prop where
  via : Operation a e xs.length le h t
  source : ∀ p, t a.view.buffer p = h a.view.buffer p
  destinationRead : Holds (target e xs.length destination) le t 0 xs

theorem bytes {a e xs le h} (live : Initialized e (.copy a) (geometry xs.length))
    (apart : a.view.buffer ≠ destination+1) (cells : Holds a le h 0 xs)
    (targetOK : Exact e xs) : ∃ t, BytesPost a e xs le h t := by
  rcases TypedArrays.Copy.normal.mpr live with copied | converted
  · have same := TypedArrays.Copy.clone copied destination h
    exact ⟨_,.clone copied same,same.separate apart,raw cells same⟩
  · let result := target e xs.length destination
    obtain ⟨t,writes⟩ := TypedArrayIndex.fill (w:=result) targetOK.1 le 0 h
    have changed := written (b:=result) apart cells targetOK.2 writes
    exact ⟨t,.convert converted changed.1,changed.2,observed writes⟩

end JsProof.Test262.SmTypedClone
