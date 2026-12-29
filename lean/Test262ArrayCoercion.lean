import Test262ArrayCoercionObserve
import Test262ArrayCoercionRead

/-!
One script heap flows through all trials, including allocations before
an abrupt completion. In addition to every written assertion, success
requires exactly the expected conversion calls on the original receiver.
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


/-- Calls are consed as they occur. The execution log is reversed. -/
def Trial.single (t : Trial) : List Conversion.Hint :=
  match t.site with
  | .length .. =>
    match t.object.value with
    | none | some .fresh => [.string,.number]
    | _ => [.number]
  | _ =>
    match t.object.string with
    | some .fresh => [.number,.string]
    | _ => [.string]

def Trial.order (t : Trial) : List Conversion.Hint :=
  match t.expect with
  | .agrees => t.single ++ t.single
  | _ => t.single

def step (h : Memory) (t : Trial) : Option Memory := do
  let a ← prepare h t
  let out ← call a.heap a.id a.goal
  let u ← conclude a.id t.expect out
  guard (decide (u.extra.log = t.order))
  return u

structure Step (h : Memory) (t : Trial) (u : Memory) : Prop where
  actual : ∃ a : Launch, Ready h t a ∧ ∃ out, Called a.heap a.id a.goal out ∧
      Observed a.id t.expect out u
  order : u.extra.log = t.order

theorem stepped {h u : Memory} {t : Trial} (ok : step h t = some u) : Step h t u := by
  obtain ⟨a,init,rest⟩ := unpack ok
  obtain ⟨out,run,rest⟩ := unpack rest
  obtain ⟨_,check,rest⟩ := unpack rest
  obtain ⟨_,trace,last⟩ := unpack rest
  cases last
  exact ⟨⟨a,ready init,out,called run,observed check⟩,of_decide_eq_true (guarded trace)⟩

def run (h : Memory) : List Trial → Bool
  | [] => true
  | t::ts => match step h t with
    | none => false
    | some u => run u ts

inductive Steps : Memory → List Trial → Memory → Prop where
  | stop : Steps h [] h
  | more : Step h t u → Steps u ts v → Steps h (t::ts) v

theorem ran {h : Memory} {ts : List Trial}
    (ok : run h ts = true) : ∃ v, Steps h ts v := by
  induction ts generalizing h with
  | nil => exact ⟨_,.stop⟩
  | cons t ts ih =>
    rw [run] at ok
    cases got : step h t with
    | none => rw [got] at ok;cases ok
    | some u =>
      rw [got] at ok
      obtain ⟨v,tail⟩ := ih ok
      exact ⟨v,.more (stepped got) tail⟩

def verify (p : Program) :=
  match start p.mode with
  | none => false
  | some h => run h p.tests

def Passed (p : Program) := ∃ h v, Started p.mode h ∧ Steps h p.tests v

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases init : start p.mode with
  | none => rw [init] at ok;cases ok
  | some h =>
    rw [init] at ok
    obtain ⟨v,exec⟩ := ran ok
    exact ⟨h,v,started init,exec⟩
end JsProof.Test262.ArrayCoercion
