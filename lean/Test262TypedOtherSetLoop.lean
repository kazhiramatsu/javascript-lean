import Test262TypedOtherSetRun
import ObjectArrayDenseTrace

/-!
The iterator over [1, 1.5, -1] uses Array.prototype.forEach, including
callback arguments and order. The callback leaves the loop array alone.
Its mutations of disjoint receivers and temporary prototype installation
are justified by the per-index derivation.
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
open ArrayCallback.Dense (events ops request buffer)

def indices : List Index := [.one,.fraction,.negative]
def values := indices.map (fun k => Objects.Value.primitive (.number k.number))

def asIndex (x : Objects.Value) : Option Index :=
  if x = .primitive (.number Index.one.number) then some .one
  else if x = .primitive (.number Index.fraction.number) then some .fraction
  else if x = .primitive (.number Index.negative.number) then some .negative
  else none

theorem asIndex_ok {k : Index} (mem : k ∈ indices) :
    asIndex (.primitive (.number k.number)) = some k := by
  cases k with
  | zero => exact False.elim ((by decide : Index.zero ∉ indices) mem)
  | _ => decide +kernel

def succeeds (big : Bool) (ts : List Trial) (x : Objects.Value) :=
  (asIndex x).any fun index => group big ts (some index)

def loopHeap := Heap.mk [buffer none values] ()
def loopCaller : Calls Unit := fun _ _ _ h => (.typeError,h)

def Loop (e : Element) (le big : Bool) (ts : List Trial) : Prop :=
  ArrayCallback.Executes (ops loopCaller 1 (succeeds big ts)) loopHeap (request 0 1)
    ⟨.normal .undef,loopHeap,events 0 1 0 values⟩ ∧
  ∀ k ∈ indices, Bracket k ∧ Executes e le big (some k) ts 0 0

variable {e : Element} {le big : Bool} {ts : List Trial}

theorem loop (ready : Basis e big) (ok : indices.all (fun k => group big ts (some k)) = true) :
    Loop e le big ts := by
  have checked := (Values.checked_all _ _).mp ok
  refine ⟨ArrayCallback.Dense.executes loopCaller 1 (xs:=values)
    (proto:=none) rfl (by decide) ?_,fun k mem => ⟨bracket k,completed ready (checked k mem)⟩⟩
  rw [values,List.all_map]
  apply (Values.checked_all _ _).mpr
  intro k mem
  rw [Function.comp_apply,succeeds,asIndex_ok mem]
  exact checked k mem

def Program.valid (p : Program) : Bool :=
  if p.loop then indices.all (fun k => group p.big p.cases (some k)) else group p.big p.cases none

def verify (p : Program) : Bool :=
  p.valid && group p.big p.outside none && decide (p.calls = 0)

def Body (p : Program) (le : Bool) (e : Element) : Prop :=
  (if p.loop then Loop e le p.big p.cases
   else Bracket .zero ∧ Executes e le p.big none p.cases 0 0) ∧
    Executes e le p.big none p.outside 0 p.calls

def Passed (p : Program) : Prop :=
  ∀ le half : Bool, Visits (Body p le) ((family p.big).elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro le half
  apply TypedArrayFamily.visits_iff.mpr
  intro e mem
  have ready := belongs mem
  obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨?_,?_⟩
  · unfold Program.valid at first
    cases run : p.loop with
    | false => rw [run] at first;exact ⟨bracket .zero,completed ready first⟩
    | true => rw [run] at first;exact loop ready first
  · rw [of_decide_eq_true last]
    exact completed ready second
end JsProof.Test262.TypedOtherSet
