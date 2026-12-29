import Test262TypedSetTablesNumeric

/-!
A successful typed-source set dispatches to the byte-preserving path
only for identical element kinds. Other equal-content-type pairs use
per-value conversion. The table verifier limits the latter path to
inputs represented exactly by both codecs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetCopy (EqualKind)
open TypedArrays.Transfer (scalarOffset)
variable {a b : Witness} {le : Bool} {h t : Bytes} {xs ys : Column} {i n m : Nat}
  {d : Number} {x : V}

theorem numeric_step (different : a.view.element ≠ b.view.element)
    (ok : recode a b le h 0 i n h = some t) :
    (ops a b le).copy ⟨[],h⟩ b.id i a.id n = some (.normal (),⟨[],t⟩) := by
  rw [ops]
  dsimp only
  have yes : b.id = b.id ∧ a.id = a.id ∧ a.view.element ≠ b.view.element :=
    ⟨rfl,rfl,different⟩
  rw [guard,ite_eq_left yes]
  change (recode a b le h 0 i n h).bind _ = _
  rw [ok];rfl

inductive Transferred (a b : Witness) (le : Bool) (x : V) (i : Nat) (xs ys : Column)
    (h t : Bytes) : Prop where
  | bits : EqualKind a b x i ys.length xs.length h t →
      Transferred a b le x i xs ys h t
  | numeric : a.view.element ≠ b.view.element →
      Runs (remote a b x) (ops a b le) ⟨[],h⟩ .start ⟨.result,.normal,⟨[],t⟩⟩ →
      Filled b le i ys h t → Transferred a b le x i xs ys h t

theorem transferred (views : Pair a b ys.length xs.length)
    (family : big a.view.element = big b.view.element) (fit : i+ys.length ≤ xs.length)
    (ok : scalarOffset x = some d) (offset : ArraySearch.truncate d = .natural i)
    (exactValues : ys.all (exactCell b.view.element) = true) (read : Contents a le h ys) :
    ∃ t, Transferred a b le x i xs ys h t := by
  by_cases same : a.view.element = b.view.element
  · exact ⟨_,.bits (TypedSetCopy.equalKind views same fit ok offset h)⟩
  have pending : Pending a b le h h 0 ys := by
    intro j v hit
    rw [Nat.zero_add,active_head]
    exact read _ _ hit
  obtain ⟨t,run,writes⟩ := recoded exactValues pending i
  refine ⟨t,.numeric same ?_ writes⟩
  refine typed_success (ctx:=remote a b x) (ops:=ops a b le) (t:=⟨[],h⟩)
    views.target.object ?_ offset views.target.inspect views.source.object views.source.inspect
    ?_ ?_ (numeric_step same run)
  · change (scalarOffset x).map _ = _
    rw [ok];rfl
  · exact (Nat.add_comm i ys.length) ▸ fit
  exact family

theorem Transferred.read (did : Transferred a b le x i xs ys h t)
    (before : Contents b le h xs) (fromSource : Contents a le h ys) :
    Contents b le t (overlay xs ys i) := by
  cases did with
  | bits done => exact TypedSetCopy.rebuilt done.exact before fromSource
  | numeric _ _ writes =>
    intro j v hit
    rcases TypedSetCopy.overlay_hit hit with ⟨k,rfl,found⟩ | ⟨away,found⟩
    · exact writes.read found
    cases away with
    | inl low => exact (stored_before writes low).trans (before _ _ found)
    | inr high => exact (stored_after writes high).trans (before _ _ found)

theorem Transferred.other (did : Transferred a b le x i xs ys h t)
    {id : ObjectId} (diff : id ≠ b.view.buffer) (j : Nat) : t id j = h id j := by
  cases did with
  | bits done => exact done.exact.separate diff j
  | numeric _ _ writes => exact untouched writes diff j

theorem Transferred.source (did : Transferred a b le x i xs ys h t)
    (diff : a.view.buffer ≠ b.view.buffer) (read : Contents a le h ys) :
    Contents a le t ys := by
  intro j v hit
  have retained : (Snapshot.mk a le t).value j = (Snapshot.mk a le h).value j := by
    unfold Snapshot.value
    apply congrArg
    apply DataViews.pack_congr
    exact fun _ _ => did.other diff _
  exact retained.trans (read _ _ hit)

theorem Transferred.fetch (did : Transferred a b le x i xs ys h t) (small : xs.length ≤ 10)
    (before : Contents b le h xs) (fromSource : Contents a le h ys)
    (size : b.length = some xs.length) {j : Nat} {v : Datum}
    (present : atIndex (overlay xs ys i) j = some v)
    {S : Type} (call : Calls S) (heap : Heap S) (fuel : Nat) :
    TypedArrayIndex.fetch call ⟨b,le,t⟩ heap (Assign.indexKey j)
      (.object b.id) fuel = some (.normal (.primitive v),heap) := by
  have inside := TypedArrayIndex.in_range.mp ⟨_,present⟩
  rw [TypedSetCopy.overlay,TypedSetCopy.applyAt_length] at inside
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
  have index := key.valid _ _ size inside
  let view := Snapshot.mk b le t
  have result := (TypedArrayIndex.present (a:=view) key.canonical index heap fuel).2.2
  rw [result,did.read before fromSource j v present]
end JsProof.Test262.TypedSetTables
