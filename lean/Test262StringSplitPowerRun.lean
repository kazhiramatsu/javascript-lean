import Test262StringSplitPowerOutcome

/-! The receiver binding survives the whole script. Assigning the
result binding replaces its only reference. The heap, including every
previous result array, flows into the next iteration. Record operand
pairs in execution order, retaining repeated occurrences. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitPower
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey arrayFn)

open Objects.Compound.Power (Engine Inputs ExactAt)

structure Program where
  receiver : Text
  rows : List Row
  deriving Lean.ToExpr

def powers : List Row → List (Nat × Nat)
  | [] => []
  | r :: rs => r.limit.pairs ++ powers rs

def operands (p : Program) := powers p.rows

def run (s : Text) (h : World) : List Row → Option World
  | [] => some h
  | r :: rs => do run s (← step s h r) rs

inductive Runs (e : Engine) (s : Text) : World → List Row → World → Prop where
  | done : Runs e s h [] h
  | more : Step e s h r t → Runs e s t rs u → Runs e s h (r::rs) u

theorem runs (ok : run s h rows = some u) (good : Accurate e (powers rows)) :
    Runs e s h rows u := by
  induction rows generalizing h with
  | nil => cases ok; exact .done
  | cons r rs ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first (fun a ha => good a (List.mem_append_left _ ha)))
      (ih rest (fun a ha => good a (List.mem_append_right _ ha)))

def check (p : Program) : Bool := (run p.receiver initial p.rows).isSome

def Verified (p : Program) :=
  ∃ final, ∀ engine, Accurate engine (operands p) → Runs engine p.receiver initial p.rows final

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p.receiver initial p.rows with
  | none => rw [hit] at ok; cases ok
  | some final => exact ⟨final,fun _ => runs hit⟩

end JsProof.Test262.StringSplitPower
