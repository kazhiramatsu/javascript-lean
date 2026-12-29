import Test262ArrayCoercionSetup

/-!
An abrupt outcome must match the selected catch or assert.throws branch.
The harness constructor and the intrinsic TypeError have different
prototypes. Calling join again for the right operand of a comparison
begins with the heap left by Array.prototype.toString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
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

def identify (h : Memory) (i p : Nat) :=
  (h.node i).any fun o => decide (o.prototype = some p)

theorem identified {h : Memory} {i p : Nat} (ok : identify h i p = true) :
    ∃ o, h.node i = some o ∧ o.prototype = some p := by
  cases found : h.node i with
  | none => rw [identify,found] at ok;cases ok
  | some o =>
    rw [identify,found] at ok
    exact ⟨o,rfl,of_decide_eq_true ok⟩

def conclude (i : Nat) : Expect → Reply → Option Memory
  | .normal d _,(.normal v,h) => do
    guard (decide (v = .primitive d))
    return h
  | .agrees,(.normal (.primitive (.text s)),h) => do
    let (.normal v,t) ← call h i (.join .undef) | none
    guard (decide (v = chars s))
    return t
  | .raised s,(.throwValue v,h) => do
    guard (decide (v = chars s))
    return h
  | .typeError test,(.typeError,h) => do
    let (j,t) := typeError h
    guard (identify t j typeProto)
    guard (!test || decide (Lineage.contains t j typeProto = some true))
    return t
  | .sentinel,(.throwValue (.object j),h) => do
    guard (identify h j harnessProto)
    return h
  | _,_ => none

inductive Observed (i : Nat) : Expect → Reply → Memory → Prop where
  | normal : Observed i (.normal d excluded) (.normal (.primitive d),h) h
  | agrees : Called h i (.join .undef) (.normal (chars s),t) →
      Observed i .agrees (.normal (chars s),h) t
  | thrown : Observed i (.raised s) (.throwValue (chars s),h) h
  | typeError : typeError h = (j,t) → t.node j = some o → o.prototype = some typeProto →
      (test = true → Lineage.contains t j typeProto = some true) →
      Observed i (.typeError test) (.typeError,h) t
  | sentinel : h.node j = some o → o.prototype = some harnessProto →
      Observed i .sentinel (.throwValue (.object j),h) h

theorem observed {i : Nat} {out : Reply} {e : Expect} {t : Memory}
    (ok : conclude i e out = some t) : Observed i e out t := by
  obtain ⟨status,h⟩ := out
  cases e with
  | normal =>
    cases status with
    | normal =>
      obtain ⟨_,matched,last⟩ := unpack ok
      cases last
      cases of_decide_eq_true (guarded matched)
      exact .normal
    | _ => cases ok
  | agrees =>
    cases status with
    | normal v =>
      cases v with
      | primitive x =>
        cases x with
        | text s =>
          obtain ⟨⟨reply,_⟩,other,rest⟩ := unpack ok
          cases reply with
          | normal v =>
            obtain ⟨_,matched,last⟩ := unpack rest
            cases last
            cases of_decide_eq_true (guarded matched)
            exact .agrees (called other)
          | _ => cases rest
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  | raised =>
    cases status with
    | throwValue =>
      obtain ⟨_,matched,last⟩ := unpack ok
      cases last
      cases of_decide_eq_true (guarded matched)
      exact .thrown
    | _ => cases ok
  | typeError test =>
    cases status with
    | typeError =>
      obtain ⟨_,checked,rest⟩ := unpack ok
      obtain ⟨_,chain,last⟩ := unpack rest
      cases last
      obtain ⟨o,found,p⟩ := identified (guarded checked)
      refine .typeError rfl found p ?_
      rintro rfl
      exact of_decide_eq_true (guarded chain)
    | _ => cases ok
  | sentinel =>
    cases status with
    | throwValue v =>
      cases v with
      | object =>
        obtain ⟨_,checked,last⟩ := unpack ok
        cases last
        obtain ⟨_,found,p⟩ := identified (guarded checked)
        exact .sentinel found p
      | _ => cases ok
    | _ => cases ok
end JsProof.Test262.ArrayCoercion
