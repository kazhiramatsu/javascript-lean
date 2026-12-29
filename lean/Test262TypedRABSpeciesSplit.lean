import Test262TypedRABSpeciesBytes
import Test262TypedRABSpeciesOrder

/-!
The final fixed test writes bytes through Uint8 and reads words through
an auto-length Uint16 view. The surviving partial lane is excluded
before copying. Its single valid low-address byte does not leak into
the destination in either byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed Witness SetRead)
open TypedArrays.Window (Prepared Request Span FreshCopy Refreshed Invoked)
open TypedArrays.Transfer (lane)
open DataViews (Bytes zeros pack pack_congr)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Region Image Buffer extent)
open IteratorResizeCallback (cells normalize emitted)
open TypedRABWindow (Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpecies (resultId outputBuffer)
open TypedRABCallback (source)
open TypedRABSlice (output)

open TypedArrays.Species (Produced)
open TypedRABSlice (current)
open TypedSpecies (selection)

open TypedRABSlice (accepts recheck verdict)
open TypedRABWindow (ops initial)
open IteratorStable (Rule Writes empty)

def tracking : Region := ⟨0,none⟩
def full : Span := ⟨0,4,false⟩

def words (bytes : Nat) := min 4 (bytes/2)
def shown (bytes i : Nat) : Datum := .number (.ofNat (if i < words bytes then 65535 else 0))
def listed (bytes : Nat) : List Datum :=
  [shown bytes 0,shown bytes 1,shown bytes 2,shown bytes 3]

def sourceView (b : Block) : Output := ⟨tracking.record .uint16 b,some b.maximum,b.data⟩
def copied (t : Block) := output tracking full (t.size/2) .uint16 t

theorem measured (b : Block) :
    (tracking.record .uint16 b).length = some (b.size/2) := by
  have fits : (tracking.view .uint16).Fits b.size :=
    (TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)
  exact TypedArrays.live_length fits

theorem laneWord {b : Block} (ok : Full b.size b.data) (le : Bool)
    {i : Nat} (covered : i < words b.size) :
    (lane (tracking.view .uint16) le i).read b.data = 65535 := by
  have small := Nat.le_trans (show i+1 ≤ words b.size from covered) (Nat.min_le_right _ _)
  have fits : i*2+2 ≤ b.size := by
    rw [← Nat.succ_mul]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp small
  change pack (b.data 0) le (0+i*2) 2 = 65535
  rw [Nat.zero_add];exact both ok fits le

theorem outputWord {t : Block} (ok : Full t.size t.data) (le : Bool) (i : Nat) :
    (copied t).get le i = .primitive (shown t.size i) := by
  have run := TypedRABSlice.copy tracking full (t.size/2) .uint16 t
  change (format .uint16).decode
    ((lane (fresh .uint16 full.count).view le i).read (copied t).data) = _
  by_cases hit : i < words t.size
  · have eq := run.bits (i:=i) le hit
    rw [show full.first = 0 from rfl,Nat.zero_add] at eq
    exact Eq.trans (congrArg (format .uint16).decode
      (eq.trans (laneWord ok le hit))) (by rw [shown,ite_eq_left hit];exact unsigned)
  · have eq := run.suffix (i:=i) le (Nat.le_of_not_lt hit)
    exact Eq.trans (congrArg (format .uint16).decode eq)
      (by rw [shown,ite_eq_right hit];exact ForOf.Resize.zero .uint16)

theorem sourceWord {h : Bytes} (ok : Full 8 h) (le : Bool) {i : Nat} (small : i < 4) :
    (sourceView ⟨8,16,h⟩).get le i = .primitive (shown 8 i) := by
  rw [shown,ite_eq_left (show i < words 8 from small)]
  exact Eq.trans (congrArg (format .uint16).decode
    (laneWord (b:=⟨8,16,h⟩) ok le (i:=i) (show i < words 8 from small))) unsigned
end JsProof.Test262.TypedRABSpecies
