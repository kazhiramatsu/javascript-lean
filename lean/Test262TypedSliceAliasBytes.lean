import Test262TypedSliceAliasCall

/-!
Read the physical words from both projections after the forward copy.
The first source byte of each subsequent iteration can be a byte
written in the previous iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrays.Window (Forward Prepared Request Span)
open TypedSpecies (Input original resultId sourceBuffer selection)
open TypedArraySetup (factories tracks)
open TypedArrayResize (format)

open TypedArrays.Transfer (Octets position)
open TypedArrays.Window (OctetWord forward)
open TypedArrays.Ranges (ascending)
open TypedWindow (rebase)
open TypedArrayStates (bufferId)

def fromPos (e : Element) : Octets := ⟨sourceBuffer,1*e.bytes⟩
def toPos (e : Element) : Octets := ⟨sourceBuffer,2*e.bytes⟩
def bytes (e : Element) (m : Bytes) := ascending (fromPos e) (toPos e) (rebase m) (3*e.bytes)
def result (e : Element) (f : Factory) (le : Bool) (m : Bytes) : Snapshot :=
  ⟨dst e f,le,bytes e m⟩
def saved (p : Program) (e : Element) (f : Factory) (le : Bool) (m : Bytes) : Snapshot :=
  ⟨original p.input e f,le,bytes e m⟩

variable {p : Program} {e : Element} {f : Factory} {le : Bool} {m : Bytes}

theorem offset (e : Element) :
    (toPos e).start = (fromPos e).start+e.bytes := Nat.succ_mul 1 _

theorem targets (p : Program) (e : Element) (f : Factory) (m : Bytes) :
    Forward (position (original p.input e f).view cut.first)
      (position (dst e f).view 0) (rebase m) (cut.count*e.bytes) (bytes e m) := by
  have a : position (original p.input e f).view cut.first = fromPos e := by
    change Octets.mk sourceBuffer (0+1*e.bytes) = _
    rw [Nat.zero_add];rfl
  have b : position (dst e f).view 0 = toPos e := by
    change Octets.mk sourceBuffer (2*e.bytes+0*e.bytes) = _
    rw [Nat.zero_mul,Nat.add_zero];rfl
  rw [a,b]
  exact forward _ _ _ _

theorem sourceLane (p : Program) (e : Element) (f : Factory) (le : Bool) (m : Bytes)
    (i : Nat) : (saved p e f le m).value (2+i) = (result e f le m).value i := by
  change (format e).decode (DataViews.pack _ le (0+(2+i)*e.bytes) _) =
    (format e).decode (DataViews.pack _ le (2*e.bytes+i*e.bytes) _)
  rw [Nat.zero_add,Nat.add_mul]
  rfl

theorem first (ready : TypedArrayIndex.Prepared p.input.sample e f le m) (i : Nat)
    (hit : i < 3) : (result e f le m).value i = .primitive p.x1 := by
  have run := forward (fromPos e) (toPos e) (rebase m) (3*e.bytes)
  have bits := run.repeated rfl (offset e) hit le
  have x := ready.liveValue (x:=p.x1) rfl 1 rfl
  apply Eq.trans (congrArg (format e).decode bits)
  change (format e).decode (DataViews.pack (m bufferId) le (1*e.bytes+0*e.bytes) e.bytes) = _
  rw [Nat.zero_mul,Nat.add_zero,← Nat.zero_add (1*e.bytes)]
  exact x

theorem last (ready : TypedArrayIndex.Prepared p.input.sample e f le m) :
    (result e f le m).value 3 = .primitive p.x5 := by
  have run := forward (fromPos e) (toPos e) (rebase m) (3*e.bytes)
  have bits := run.suffix (Nat.le_refl 3) le
  have x := ready.liveValue (x:=p.x5) rfl 5 rfl
  apply Eq.trans (congrArg (format e).decode bits)
  change (format e).decode (DataViews.pack (m bufferId) le (2*e.bytes+3*e.bytes) e.bytes) = _
  rw [← Nat.add_mul,← Nat.zero_add ((2+3)*e.bytes)]
  exact x

theorem unchanged (p : Program) (e : Element) (f : Factory) (le : Bool) (m : Bytes)
    {i : Nat} (early : i < 2) :
    (saved p e f le m).value i = (p.input.sample.snapshot e f le m).value i := by
  change (format e).decode (DataViews.pack ((bytes e m) sourceBuffer) le (0+i*e.bytes) e.bytes) =
    (format e).decode (DataViews.pack (m bufferId) le (0+i*e.bytes) e.bytes)
  apply congrArg
  rw [Nat.zero_add]
  apply DataViews.pack_congr
  intro j within
  have low : i*e.bytes+j < 2*e.bytes := by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left within _)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ early
  exact (forward (fromPos e) (toPos e) (rebase m) (3*e.bytes)).outside (.inr (.inl low))
end JsProof.Test262.TypedSliceAlias
