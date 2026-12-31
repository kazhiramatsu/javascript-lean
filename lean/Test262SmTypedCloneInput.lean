import Test262SmTypedCloneBytes

/-!
One admitted payload works for every numeric constructor in the shell. The actual array literal, iterator and indexed writes connect the source numbers to the backing bytes.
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


open SmTypedShell (order)
open SmTypedLoop (Literal drain)
open TypedColumn (Normalized ready witness)
open TypedArrayWrite (scalar isBig)

def cell (e : Element) (x : Datum) : Bool :=
  exactCell e x && HarnessSelf.equal (converted e x) (.primitive x) &&
  decide (scalar (isBig e) x = some (.normal x))

def admissible (e : Element) (xs : Payload) := xs.all (cell e)

structure ValuesFit (e : Element) (xs : Payload) : Prop where
  lane : Exact e xs
  scalar : ∀ x ∈ xs, TypedArrayWrite.scalar (isBig e) x = some (.normal x)

theorem cells_iff {e xs} : admissible e xs = true ↔ ValuesFit e xs := by
  rw [admissible,Values.checked_all]
  have laneOK (x : Datum) : cell e x = true ↔
      (exactCell e x = true ∧ converted e x = .primitive x) ∧
      scalar (isBig e) x = some (.normal x) := by
    rw [cell,Bool.and_eq_true,Bool.and_eq_true,HarnessSelf.same_iff,decide_eq_true_eq]
  constructor
  · intro ok
    have all := fun x h => (laneOK x).mp (ok x h)
    exact ⟨⟨(Values.checked_all ..).mpr fun x h => (all x h).1.1,fun x h => (all x h).1.2⟩,
      fun x h => (all x h).2⟩
  · intro ok x h
    exact (laneOK x).mpr ⟨⟨(Values.checked_all ..).mp ok.lane.1 x h,ok.lane.2 x h⟩,ok.scalar x h⟩

theorem ValuesFit.normalized {e xs} (fit : ValuesFit e xs) : Normalized e xs xs := by
  have all := fit.lane.1
  have scalar := fit.scalar
  clear fit
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨_,_,enc,read⟩ := ByteConversions.compare_iff.mp all.1
    exact .cons (.primitive (scalar x (.head _)) enc read)
      (ih all.2 (fun y hit => scalar y (.tail _ hit)))

def accepts (xs : Payload) : Bool :=
  decide (xs.length ≤ 4096) &&
    (drain (xs.map Value.primitive)).isSome &&
    order.all (fun e => admissible e xs)

structure Accepted (xs : Payload) : Prop where
  small : xs.length ≤ 4096
  array : Literal (xs.map Value.primitive)
  every : ∀ e ∈ order, ValuesFit e xs

theorem accepts_iff {xs} : accepts xs = true ↔ Accepted xs := by
  have lit : (drain (xs.map Value.primitive)).isSome = true ↔ Literal (xs.map Value.primitive) := by
    rw [← SmTypedLoop.drain_iff]
    cases drain (xs.map Value.primitive) with
    | none => decide
    | some a => cases a; exact ⟨fun _ => rfl,fun _ => rfl⟩
  rw [accepts,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,lit,Values.checked_all]
  exact ⟨fun h => ⟨h.1.1,h.1.2,fun e mem => cells_iff.mp (h.2 e mem)⟩,
    fun h => ⟨⟨h.small,h.array⟩,fun e mem => cells_iff.mpr (h.every e mem)⟩⟩

theorem numeric {g c} (hit : c ∈ roster g) : c.element ∈ order ∧ big c.element = false := by
  obtain ⟨a,b⟩ := SmTypedShell.no_bigint hit
  have valid (e : Element) (h : e ≠ .bigInt64) (k : e ≠ .bigUint64) :
      e ∈ order ∧ big e = false := by
    cases e <;> first | decide | contradiction
  exact valid c.element a b

def record (e : Element) (xs : Payload) : Witness :=
  witness false xs e .passthrough

theorem Accepted.prepared {e xs} (ok : Accepted xs) (mem : e ∈ order) :
    SmTypedInput.Prepared e xs xs := by
  have legal : ready false xs e = true := by
    change ((decide (xs.length ≤ 4096) && true) && decide (xs.length ≤ 4096)) = true
    rw [decide_eq_true ok.small];rfl
  have list := ok.array
  unfold Literal at list
  rw [List.length_map] at list
  refine ⟨list,legal,?_⟩
  intro le
  exact TypedColumn.built (flags:=⟨false,false,false⟩) legal
    (TypedColumn.normalize_iff.mpr (ok.every e mem).normalized)
    (fun _ => rfl) (.head _) le

theorem reads {e xs} (ok : SmTypedInput.Prepared e xs xs) (le : Bool) :
    ∃ log, TypedColumn.Built false xs xs e .passthrough le log ∧
      DataViews.Admits DataViews.Update.word log ∧
      ∀ pick, DataViews.Admits pick log →
        Holds (record e xs) le (DataViews.replay pick log) 0 xs := by
  obtain ⟨log,b,yes,each⟩ := ok.read le
  refine ⟨log,b,yes,?_⟩
  intro pick valid i x hit
  rw [Nat.zero_add]
  exact each pick valid i x hit

end JsProof.Test262.SmTypedClone
