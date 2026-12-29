import Test262TypedRABFillOneObserve

/-!
A no-helper Script with a length-tracking Int8 view. Successful
execution includes all assertions in order for either byte order,
the same receiver, and the heap after the in-place write loop.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFillOne
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedRABFill (operations tracking Writes writeRange writes_iff)
open TypedArrays.Ranges (Request Runs Ops)
open TypedArrayWrite (Layout)
open IteratorResizeCallback (State Memory)
open IteratorSearch (Edit argument start update)
open Resizable (Block Resize resized)
open TypedArrays (Element View)

def check (p : Program) (le : Bool) : Bool :=
  let c := layout le
  decide (Seen (c.snapshot (origin p)) 0 p.oldZero) &&
  match writeRange c (scalar p) (beforeWrite p) 0 (count p) with
  | none => false
  | some t => observe (c.snapshot t) 0 p.expected

def verify (p : Program) := decide (Ready p) && check p false && check p true

structure Run (p : Program) (le : Bool) : Prop where
  initialRead : Seen ((layout le).snapshot (origin p)) 0 p.oldZero
  result : ∃ t, Writes (layout le) (scalar p) (beforeWrite p) 0 (count p) t ∧
    t.capacity = .live p.changed ∧ t.heap = update start ∧
    Observed ((layout le).snapshot t) 0 p.expected ∧
    ∀ i, p.initial ≤ i →
      ((layout le).snapshot t).value i = ((layout le).snapshot (beforeWrite p)).value i

theorem ran {p le} (ok : check p le = true) : Run p le := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true first,?_⟩
  cases exec : writeRange (layout le) (scalar p) (beforeWrite p) 0 (count p) with
  | none => rw [exec] at rest;cases rest
  | some t =>
    rw [exec] at rest
    have written := writes_iff.mp exec
    refine ⟨t,written,written.frame.1,written.frame.2.1,observed rest,?_⟩
    intro i ge
    apply written.outside
    rw [Nat.zero_add]
    exact .inr (Nat.le_trans (Nat.min_le_left _ _) ge)

def Passed (p : Program) := Setup p ∧ p.expected.length = p.changed ∧ ∀ le, Run p le

theorem verified {p} (ok : verify p = true) : Passed p := by
  obtain ⟨part,yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,no⟩ := Bool.and_eq_true_iff.mp part
  have ready := of_decide_eq_true valid
  exact ⟨setup ready,ready.2.2.2.2.2,fun le => by cases le <;> apply ran <;> assumption⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRABFillOne
