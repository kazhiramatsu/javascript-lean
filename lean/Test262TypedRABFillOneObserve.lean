import Test262TypedRABFillOnePlan
import Test262TypedRABSpanEffect

/-!
Read the old and the refreshed lengths on the same Int8 view.
Validate every observed index against its capacity and use exactly
the bytes after the converted scalar's writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFillOne
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedRABFill (operations tracking Writes writeRange writes_iff)
open TypedArrays.Ranges (Request Runs Ops)
open TypedArrayWrite (Layout)
open IteratorResizeCallback (State Memory)
open IteratorSearch (Edit argument start update)
open Resizable (Block Resize resized)
open TypedArrays (Element View)

open TypedRABSpan (Converted)
def receiver : TypedArrayStates.Layout := ⟨.int8,0,none⟩

theorem length_read (n : Nat) :
    TypedGetter.Returned receiver (.live n) .length (TypedArrayBrands.number n) := by
  have fits : receiver.view.Fits n := ⟨Nat.zero_le _,Nat.le_refl _⟩
  apply TypedGetter.read_live (count:=n) fits
  rw [TypedArrayStates.Layout.record,TypedArrays.live_length fits]
  change some (n / 1) = some n
  rw [Nat.div_one]

theorem measured_state (b : Block) (h : Memory) (le : Bool) :
    ((layout le).record (state b h)).length = some b.size := by
  have fits : (layout le).view.Fits b.size := ⟨Nat.zero_le _,Nat.le_refl _⟩
  rw [TypedArrayWrite.Layout.record,state,TypedArrays.live_length fits]
  change some (b.size / 1) = some b.size
  rw [Nat.div_one]

abbrev Ready (p : Program) :=
  p.initial ≤ p.maximum ∧ p.changed ≤ p.maximum ∧ p.maximum ≤ 8 ∧
  p.oldLength = p.initial ∧ p.newLength = p.changed ∧ p.expected.length = p.changed

structure Setup (p : Program) : Prop where
  fit : receiver.view.Fits p.initial
  size : DataViews.toIndex (.ofNat p.initial) = .ok p.initial
  capacity : DataViews.toIndex (.ofNat p.maximum) = .ok p.maximum
  valid : p.initial ≤ p.maximum
  getter : TypedGetter.Returned receiver (.live p.initial) .length (TypedArrayBrands.number p.oldLength)
  target : TypedRange.Lookup "fill" TypedRange.filler receiver (.live p.initial)
  valueOf : Converted (edit p)
  index : DataViews.toIndex (.ofNat p.changed) = .ok p.changed
  growth : Resize 0 (initial p) p.changed true (true,grown p)
  bound : ∀ le h, (ops p).check h =
    ((layout le).record (if h.extra.resized then beforeWrite p else origin p)).length
  plan : Runs (ops p) start request (.normal (.fill (scalar p) 0 (count p)),update start)
  getNew : TypedGetter.Returned receiver (.live p.changed) .length (TypedArrayBrands.number p.newLength)

theorem setup {p : Program} (ok : Ready p) : Setup p := by
  obtain ⟨fits,within,small,old,new,_⟩ := ok
  have hi := Nat.le_trans small (by decide : 8 ≤ ArraySearch.limit)
  refine ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,DataViews.index_natural (Nat.le_trans fits hi),
    DataViews.index_natural hi,fits,?_,TypedRange.fill_lookup _ _,IteratorSearch.valueOf _,
    DataViews.index_natural (Nat.le_trans within hi),.transferred within,?_,prepared p,?_⟩
  · rw [old]
    exact length_read _
  · intro le h
    change tracking.length (if h.extra.resized then p.changed else p.initial) = _
    cases h.extra.resized
    · exact (measured _).trans (measured_state (initial p) start le).symm
    · exact (measured _).trans (measured_state (grown p) (update start) le).symm
  · rw [new]
    exact length_read _

abbrev Seen (a : TypedArrayIndex.Snapshot) (i expected : Nat) :=
  a.descriptor (.ofNat i) = some (.fresh (num expected))

def observe (a : TypedArrayIndex.Snapshot) (i : Nat) : List Nat → Bool
  | [] => true
  | n::ns => decide (Seen a i n) && observe a (i+1) ns

inductive Observed (a : TypedArrayIndex.Snapshot) : Nat → List Nat → Prop
  | done : Observed a i []
  | next : Seen a i n → Observed a (i+1) ns → Observed a i (n::ns)

theorem observed {a i ns} (ok : observe a i ns = true) : Observed a i ns := by
  induction ns generalizing i with
  | nil => exact .done
  | cons n ns ih =>
    obtain ⟨read,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (of_decide_eq_true read) (ih rest)
end JsProof.Test262.TypedRABFillOne
