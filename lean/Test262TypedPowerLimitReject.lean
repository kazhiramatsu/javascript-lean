import Test262TypedPowerLimitNumbers
import Test262TypedWithCast

/-!
Use the replacement machine's range result, not its callback-throw path.
Both primitive arguments are converted before the second length read.
Each rejected call preserves the same receiver and conversion heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)
open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (toLength truncate limit)
set_option exponentiation.threshold 4096

open TypedArrays.Replacement (Checked plan current)
open TypedArrays.Relative (within)
open TypedWith (machine start)
open TypedArrayIndex (Snapshot)

def primitive (x : Number) : V := .primitive (.number x)

def Call.invalid (n : Nat) (c : Call) :=
  match c.index.eval target with
  | none => false
  | some x => (within n (truncate x) n).isNone

def Rejected (engine : Engine) (a : Snapshot) (c : Call) :=
  ∃ x, c.index.eval (answer engine) = some x ∧
    Checked (machine .plain a.record.length) start (primitive x) (primitive c.value)
      (.normal .range,start)

inductive Ordered (engine : Engine) (a : Snapshot) : List Call → Prop where
  | done : Ordered engine a []
  | next : Rejected engine a c → Ordered engine a cs → Ordered engine a (c::cs)

variable {a : Snapshot} {engine : Engine} {n : Nat} {c : Call} {cs : List Call}

theorem rejected (size : a.record.length = some n) (exactAt : ExactAt engine 2 53)
    (ok : c.invalid n = true) : Rejected engine a c := by
  unfold Call.invalid at ok
  cases actual : c.index.eval target with
  | none => rw [actual] at ok;cases ok
  | some x =>
    rw [actual] at ok
    dsimp only at ok
    have bad : within n (truncate x) n = none := by
      cases atIndex : within n (truncate x) n with
      | none => rfl
      | some k => rw [atIndex] at ok;cases ok
    refine ⟨x,(translated exactAt c.index).trans actual,?_⟩
    rw [size]
    exact (current (ops:=machine .plain (some n)) (n:=n) (x:=x)
      (v:=.number c.value) (t:=start) rfl rfl rfl).mpr (.rejected bad)

theorem ordered (size : a.record.length = some n) (exactAt : ExactAt engine 2 53)
    (ok : cs.all (Call.invalid n) = true) : Ordered engine a cs := by
  induction cs with
  | nil => exact .done
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (rejected size exactAt ok.1) (ih ok.2)
end JsProof.Test262.TypedPowerLimit
