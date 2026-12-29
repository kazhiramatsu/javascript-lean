import Test262StackAccessCore
import Test262StackAccessRealm
import ObjectProxyMutationProof
import ObjectProxyMutationWrite

/-!
Lift SetterThatIgnoresPrototypeProperties to proxy operations. Both methods receive the original receiver. The descriptor report chooses one continuation and threads its heap. Rejection and all abrupt completions remain distinguishable from unsupported dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)
namespace P
open JsProof.Objects.Proxies.Forward.Mutations

variable {S : Type}

def desc (v : V) := Fields.full (.fresh v)

def route (ops : API S) (fuel i : Nat) (v : V) (d : Option Descriptor) (h : Heap S) :=
  match d with
  | none => define ops fuel key (desc v) h i
  | some _ => write ops fuel fuel i key v h i

def step (ops : API S) (fuel i : Nat) (v : V) (d : Option Descriptor) (h : Heap S) :=
  (route ops fuel i v d h).map (strictResult .undef)

def invoke (ops : API S) (fuel i : Nat) (v : V) (h : Heap S) :=
  if i = home then some (.typeError,h) else do
    let report ← own ops fuel key h i
    report.bind (step ops fuel i v)

def apply (ops : API S) (fuel : Nat) (h : Heap S) : V → V → Option (Outcome S V)
  | .object i,.primitive (.text s) => invoke ops fuel i (text s) h
  | _,_ => some (.typeError,h)

inductive Branch (ops : API S) (fuel i : Nat) (v : V) :
    Option Descriptor → Heap S → Outcome S V → Prop where
  | create : Defined ops fuel key (desc v) h i exit →
      Branch ops fuel i v none h (strictResult .undef exit)
  | write : Written ops fuel fuel i key v h i exit →
      Branch ops fuel i v (some d) h (strictResult .undef exit)

inductive Applied (ops : API S) (fuel i : Nat) (v : V) (h : Heap S) :
    Outcome S V → Prop where
  | same : i = home → Applied ops fuel i v h (.typeError,h)
  | abrupt : i ≠ home → Reported ops fuel key h i (.throwValue e,t) →
      Applied ops fuel i v h (.throwValue e,t)
  | typeError : i ≠ home → Reported ops fuel key h i (.typeError,t) →
      Applied ops fuel i v h (.typeError,t)
  | next : i ≠ home → Reported ops fuel key h i (.normal d,t) →
      Branch ops fuel i v d t out → Applied ops fuel i v h out

variable {ops : API S} {h t : Heap S} {fuel i : Nat} {v : V} {out : Outcome S V}

theorem branch_iff : step ops fuel i v d t = some out ↔ Branch ops fuel i v d t out := by
  constructor
  · intro ok
    unfold step at ok
    cases exit : route ops fuel i v d t with
    | none => rw [exit] at ok; cases ok
    | some w =>
      rw [exit] at ok
      cases ok
      cases d with
      | none => exact .create (defined_iff.mp exit)
      | some => exact .write (write_iff.mp exit)
  · intro act
    cases act with
    | create run => rw [step,route,defined_iff.mpr run];rfl
    | write run => rw [step,route,write_iff.mpr run];rfl

theorem applied_iff :
    apply ops fuel h (.object i) (text s) = some out ↔ Applied ops fuel i (text s) h out := by
  change invoke ops fuel i (text s) h = some out ↔ _
  constructor
  · intro ok
    rw [invoke] at ok
    split at ok
    next eq => cases ok;exact .same eq
    next ne =>
      cases initial : own ops fuel key h i with
      | none => rw [initial] at ok;cases ok
      | some r =>
        obtain ⟨c,t⟩ := r
        rw [initial] at ok
        cases c with
        | typeError => cases ok;exact .typeError ne (reported_iff.mp initial)
        | throwValue => cases ok;exact .abrupt ne (reported_iff.mp initial)
        | normal => exact .next ne (reported_iff.mp initial) (branch_iff.mp ok)
  · intro ok
    cases ok with
    | same eq => rw [invoke,ite_eq_left eq]
    | abrupt ne initial | typeError ne initial =>
      rw [invoke,ite_eq_right ne,reported_iff.mpr initial];rfl
    | next ne initial run =>
      rw [invoke,ite_eq_right ne,reported_iff.mpr initial]
      exact branch_iff.mpr run

theorem no_home_dispatch (ops : API S) (n : Nat) (s : Text) (h : Heap S) :
    apply ops n h (.object home) (text s) = some (.typeError,h) :=
  applied_iff.mpr (.same rfl)

theorem exhausted {n : Nat} (ne : i ≠ home) (miss : own ops n key h i = none) (s : Text) :
    apply ops n h (.object i) (text s) = none := by
  change invoke _ _ _ _ _ = none
  rw [invoke,ite_eq_right ne,miss];rfl

end P

end JsProof.Test262.StackProxy
