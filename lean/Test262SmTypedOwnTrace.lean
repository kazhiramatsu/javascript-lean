import Test262SmTypedOwnChild
import ObjectArrayDenseTrace
import Test262Reflexivity

/-!
Replay forEach over the frozen shell array with its true non-writable slots. The trace includes constructor identity, ascending index, thisArg, callback and array receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open SmTypedShell (source arrayId frozen)
open ArrayCallback (Executes)
open ArrayCallback.Dense (ops request events)

def all := (roster .any).map Ctor.value
def byte (x : V) := HarnessSelf.equal x nativeByte.value

def enabled (native other : Bool) (x : V) := if byte x then native else other
def visit (native other : Bool) := ops deny 255 (enabled native other)
def task := ArrayCallback.Dense.request arrayId 255
def returned : ArrayCallback.Trail Unit :=
  ⟨.normal .undef,source .any,events arrayId 255 0 all⟩

theorem exactLength : all.length = 20 ∧ (all.filter byte).length = 1 ∧
    (all.filter fun x => !byte x).length = 19 := ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 3500000 in
theorem executed :
    ArrayCallback.run (visit true true) (source .any) task 20 = some returned := by kernel_rfl

def Traversed (native other : Bool) :=
  Integrity.Holds .frozen (frozen .any) ∧
  Executes (visit native other) (source .any) task returned

theorem traced {native other} (a : native = true) (b : other = true) :
    Traversed native other := by
  cases a;cases b
  exact ⟨SmTypedShell.readonly _,(ArrayCallback.run_iff.mp executed).1⟩

theorem traced_iff {a b} : Traversed a b ↔ a = true ∧ b = true := by
  refine ⟨fun ok => ?_,fun h => traced h.1 h.2⟩
  have room : returned.events.length ≤ 20 := Nat.le_refl _
  have pass := ArrayCallback.run_iff.mpr ⟨ok.2,room⟩
  cases a <;> cases b
  · have stop : ArrayCallback.run (visit false false) (source .any) task 20 = none := by kernel_rfl
    rw [stop] at pass; cases pass
  · have stop : ArrayCallback.run (visit false true) (source .any) task 20 = none := by kernel_rfl
    rw [stop] at pass; cases pass
  · have stop : ArrayCallback.run (visit true false) (source .any) task 20 = none := by kernel_rfl
    rw [stop] at pass; cases pass
  · exact ⟨rfl,rfl⟩

end JsProof.Test262.SmTypedOwn
