import Test262ArraySignedWrapper

/-!
Strict equality intentionally does not distinguish the zero signs.
The second test reads the same property and uses real Number division.
Object identity and the NaN harness check take independent paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySigned
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ArrayCoercion (src Memory Book inert)
open Compound.ArithmeticNumber (quotient)
open KeyedTable.Read (number)

set_option exponentiation.threshold 4096

def ratio (x : Number) : Option Number → Bool
  | none => true
  | some r =>
    match quotient (.ofNat 1) x with
    | none => false
    | some d => d.strictEqual r

def Reciprocal (x : Number) : Option Number → Prop
  | none => True
  | some r => ∃ d, quotient (.ofNat 1) x = some d ∧ d.strictEqual r = true

theorem divided {x r} (ok : ratio x r = true) : Reciprocal x r := by
  cases r with
  | none => exact True.intro
  | some =>
    rw [ratio] at ok
    cases got : quotient (.ofNat 1) x with
    | none => rw [got] at ok;cases ok
    | some d => rw [got] at ok;exact ⟨d,got,ok⟩

def check (v w : V) : Check → Bool
  | .same n => match w with
    | .primitive d => Harness.same d (.number n)
    | _ => false
  | .alias => decide (v = w)
  | .strict n q => match w with
    | .primitive (.number x) => x.strictEqual n && ratio x q
    | _ => false

inductive Observed (v : V) : V → Check → Prop where
  | same : Harness.same d (.number n) = true → Observed v (.primitive d) (.same n)
  | alias : Observed v v .alias
  | strict : x.strictEqual n = true → Reciprocal x q →
      Observed v (.primitive (.number x)) (.strict n q)

theorem observed {v w c} (ok : check v w c = true) : Observed v w c := by
  cases c with
  | same => cases w <;> first | cases ok | exact .same ok
  | alias =>
    cases of_decide_eq_true ok
    exact .alias
  | strict =>
    cases w with
    | primitive d =>
      cases d with
      | number =>
        obtain ⟨equal,rat⟩ := Bool.and_eq_true_iff.mp ok
        exact .strict equal (divided rat)
      | _ => cases ok
    | _ => cases ok

theorem zero_sign :
    Number.negZero.strictEqual .posZero = true ∧
    ratio .negZero (some .negInfinity) = true ∧ ratio .negZero (some .posInfinity) = false ∧
    ratio .posZero (some .posInfinity) = true ∧ ratio .posZero (some .negInfinity) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem nan_distinction : Number.nan.strictEqual .nan = false ∧
    Harness.same (.number .nan) (.number .nan) = true := ⟨rfl,rfl⟩
end JsProof.Test262.ArraySigned
