import Test262TypedOtherSetContract

/-!
Two independently allocated typed views. The caller can supply a longer
receiver at a missing target key, a shorter receiver at a present target
key or a matching receiver at a present target key. Only the last case
converts the wrapper. The expected Number result is itself obtained by
constructing and reading another view of the same element kind.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

structure Claim where
  wrapper : Bool
  command : Command
  observed : Observation
  extra : Option Nat
  deriving DecidableEq

def Trial.claim (t : Trial) : Claim := ⟨t.wrapper,t.command,t.expect,t.extra⟩
def Claim.value (c : Claim) := if c.wrapper then boxed else tracked

def receiverHit (k : Index) (two : Bool) := (k.hit (span two)).isSome

def predicted (big targetHit own : Bool) : Claim :=
  if targetHit then
    if own then ⟨true,.reflect true,if big then .two else .converted,none⟩
    else ⟨false,.reflect false,.absent,none⟩
  else ⟨false,.reflect true,if own then .one else .absent,none⟩

def viewCheck (big : Bool) (t : Trial) (k : Index) (two : Bool) :=
  decide (t.claim = predicted big (t.hit k) (receiverHit k two))

def Saw (big le : Bool) (k : Index) (e : Element) (a : Snapshot) : Observation → Prop
  | .absent => a.descriptor k.number = none
  | .one => a.descriptor k.number = some (.fresh (.primitive (scalar big 1)))
  | .two => big = true ∧ a.descriptor k.number = some (.fresh (.primitive (.big 2)))
  | .converted =>
    big = false ∧ ∃ d z, Produced e le (unbox big) d false z ∧
      TargetCheck z .zero d true ∧ a.descriptor k.number = some (.fresh (.primitive d))
  | .same => False

def TypedEffect (a : Snapshot) (e : Element) (le big : Bool) (k : Index)
    (two : Bool) (claim : Claim) : Prop :=
  ∃ b mode after, Produced e le (scalar big 1) (scalar big 1) two b ∧
    Routed a k.key k.number callbackId claim.value (typed (fromView b) big k)
      (load b 0) mode claim.command.expects after ∧
    after.heap.extra = 0 ∧ Saw big le k e ((fromView b).snapshot after) claim.observed

variable {big le : Bool} {e : Element} {a b : Snapshot} {t : Trial}
  {k : Index} {two : Bool}

theorem converted {d : Datum} (source : Source e (unbox big) d false)
    (exact : big = true → d = .big 2)
    (seen : b.descriptor k.number = some (.fresh (.primitive d))) :
    Saw big le k e b (if big then .two else .converted) := by
  cases big with
  | true => exact ⟨rfl,by rw [← exact rfl];exact seen⟩
  | false =>
    obtain ⟨z,created⟩ := source.start le
    exact ⟨rfl,d,z,created,created.checked .zero,seen⟩

theorem typed_effect (basis : Basis e big)
    (target : Produced e le (scalar big 0) (scalar big 0) t.doubled a)
    (checked : viewCheck big t k two = true) : TypedEffect a e le big k two t.claim := by
  rw [of_decide_eq_true checked]
  obtain ⟨_,ones,box⟩ := basis
  obtain ⟨b,source⟩ := (ones two).start le
  let ops := typed (fromView b) big k
  let start := load b 0
  have diff : callbackId ≠ a.record.id := by rw [target.layout.1];decide
  have choice : select a k.number ops start =
      if t.hit k then action (b.descriptor k.number) else .skip := target.select k ops start
  have recv : b.descriptor k.number =
      if receiverHit k two then some (.fresh (.primitive (scalar big 1))) else none :=
    source.own k
  cases first : t.hit k with
  | false =>
    rw [first] at choice
    refine ⟨b,.skip,start,source,⟨k.routed.2,diff,selected_iff.mp choice,rfl⟩,rfl,?_⟩
    cases key : receiverHit k two <;> rw [key] at recv <;> exact recv
  | true =>
    rw [first,recv] at choice
    cases key : receiverHit k two with
    | false =>
      rw [key] at recv choice
      exact ⟨b,.create,start,source,⟨k.routed.2,diff,selected_iff.mp choice,
        outside recv 0 big⟩,rfl,recv⟩
    | true =>
      rw [key] at recv choice
      obtain ⟨i,valid,_⟩ := TypedArrayIndex.descriptor_iff.mp recv
      obtain ⟨d,ready,exact⟩ := box
      have lane : Converts b.record.view.element (unbox big) d := by
        rw [source.layout.2.1]
        exact TypedColumn.lane_iff.mp ready.lane
      obtain ⟨s,write,kept,post⟩ := inside (a:=b) (k:=k) valid lane 0
      exact ⟨b,.update,s,source,⟨k.routed.2,diff,selected_iff.mp choice,write⟩,
        kept,converted ready exact post⟩
end JsProof.Test262.TypedOtherSet
