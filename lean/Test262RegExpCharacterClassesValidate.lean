import ObjectRegExpEscapeMatcher
import Test262StringPatternValues
import Test262StringCallArgument

/-! The script's first successful branch never enters the diagnostic
loop. Every RegExp.test and the final array operations are required.
The only observable array in these untouched diagnostics is errors. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Test262.RegExpCharacterClasses
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text)

open StringScripts (World getter proto)
open PrimitiveHome (key)

structure Program where
  input : Block
  escape : Escape
  positive : Bool
  expected : Nat
  message : Text
  deriving Lean.ToExpr

def modes : List Alphabet := [.units,.unicode,.sets]
def subject (p : Program) := text p.input.points

inductive Quiet (p : Program) (h : World) : List Alphabet → World → Prop where
  | done : Quiet p h [] h
  | step : (Matched m p.escape p.positive (subject p) ↔ p.positive = true) →
      Quiet p h rest t → Quiet p h (m::rest) t

theorem iterated (certificate : Validated p.input p.escape p.positive) (h : World)
    (ms : List Alphabet) : Quiet p h ms h := by
  induction ms with
  | nil => exact .done
  | cons m _ ih => exact .step (certificate.result m) ih

theorem unchanged (steps : Quiet p h ms t) : h = t := by
  induction steps with
  | done => rfl
  | step _ _ ih => exact ih

def realm : World :=
  {nodes := [{},proto 0 [(key "join", BoxedBrand.link 2)],proto 0],extra := {}}

def comma : Objects.Value := .primitive (.text [44])

def EmptyTest (a : StringPatternValues.Table) (t : World) : Prop :=
  StringPatternValues.Allocated realm [] a t ∧
  Get getter t a.id Assign.lengthKey (.object a.id) 3 (.normal (.primitive (.number (.ofNat 0))),t) ∧
  Get getter t a.id (key "join") (.object a.id) 3 (.normal (.object 2),t) ∧
  ArrayJoin.Executes StringCalls.joinOps t (.object a.id) comma (.normal [],t) 0

theorem empty_test : ∃ a t, EmptyTest a t := by
  let pair := (StringPatternValues.literal realm []).getD (⟨0,0⟩,realm)
  have ok : StringPatternValues.literal realm [] = some (pair.1,pair.2) := rfl
  refine ⟨pair.1,pair.2,StringPatternValues.allocated ok,get_iff.mpr rfl,get_iff.mpr rfl,?_⟩
  have hit := (ArrayJoin.invoke_iff.mp (show ArrayJoin.invoke StringCalls.joinOps pair.2
    (.object pair.1.id) comma 0 = some (.normal [],pair.2) from rfl))
  obtain ⟨n,ran,small⟩ := hit
  rw [Nat.eq_zero_of_le_zero small] at ran
  exact ran

end JsProof.Test262.RegExpCharacterClasses
