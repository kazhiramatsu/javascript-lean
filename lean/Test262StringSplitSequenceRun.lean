import Test262StringSplitSequenceRead

/-! A single heap threads all calls and all result comparisons. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)

abbrev run := WorldReplay.run step

inductive Runs : World → List Row → World → Prop where
  | done : Runs h [] h
  | next : Step h r t → Runs t rest u → Runs h (r :: rest) u

theorem runs {xs : List Row} (ok : run h xs = some t) : Runs h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨u,a,b⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped a) (ih b)

def check (p : Program) :=
  (beginScript p.first).any (fun t => (run t p.rest).isSome)

def Verified (p : Program) := ∃ t u, Began p.first t ∧ Runs t p.rest u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases prepared : beginScript p.first with
  | none => rw [prepared] at ok;cases ok
  | some t =>
    rw [prepared] at ok
    change (run t p.rest).isSome = true at ok
    cases result : run t p.rest with
    | none => rw [result] at ok;cases ok
    | some u => exact ⟨t,u,began prepared,runs result⟩

end JsProof.Test262.StringSplitSequence
