import Test262ArrayIntrinsicRead
import Test262ArrayIntrinsicExecute

/-!
A single actual heap, including the proxy revocation state and mutations
of intrinsic prototypes, flows from one statement into the next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration
def run (h : World) : List Command → Bool
  | [] => true
  | t::ts => match step h t with
    | none => false
    | some u => run u ts

inductive Steps : World → List Command → World → Prop where
  | stop : Steps h [] h
  | more : Step h t u → Steps u ts v → Steps h (t::ts) v

theorem ran {h : World} {ts : List Command}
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
  match start with
  | none => false
  | some h => run h p.tests

def Passed (p : Program) := ∃ h v, Started h ∧ Steps h p.tests v

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases init : start with
  | none => rw [init] at ok;cases ok
  | some h =>
    rw [init] at ok
    obtain ⟨v,exec⟩ := ran ok
    exact ⟨h,v,started init,exec⟩
end JsProof.Test262.ArrayIntrinsic
