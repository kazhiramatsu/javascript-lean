import Test262TemporalConstructorEventsSpread
import Test262TemporalHelpers

/-!
Replay the iterator, number conversions and constructor against
the same source list. Both the field assertion and the exact log
comparison must succeed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)

def Program.input (p : Program) : Input :=
  ⟨.dateTime,p.args.map literal ++ [.text p.calendar]⟩

def target := TemporalBuiltin.Target.ctor "PlainDateTime"

def check (p : Program) :=
  target.admitted && (spread p.args).isSome && checkLog (eventsFor 0 p.args) p.expected &&
    p.input.evaluate.any (fun v => TemporalHelpers.check v .dateTime p.answer)

structure Evaluation (p : Program) (v : Payload) : Prop where
  listed : target.Listed
  array : Spread p.args
  reads : Converts 0 p.args [] p.expected
  source : p.input.evaluate = some v
  valid : p.input.Valid v
  result : TemporalHelpers.Matches v .dateTime p.answer

theorem member_literal {n xs} (member : n ∈ xs) : literal n ∈ List.map literal xs := by
  induction member with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem evaluated {p} (ok : check p = true) : ∃ v, Evaluation p v := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨listed,spreadOk⟩,same⟩,tested⟩ := ok
  obtain ⟨_,built⟩ := TemporalFieldEvents.present spreadOk
  cases hit : p.input.evaluate with
  | none => rw [hit] at tested; cases tested
  | some v =>
    rw [hit] at tested
    have valid := TemporalConstruct.valid hit
    have safe : ∀ n, n ∈ p.args → (literal n).Exact := by
      intro n member
      exact valid.1 _ (List.mem_append_left _ (member_literal member))
    have log := converts 0 p.args [] safe
    rw [List.nil_append,log_eq same] at log
    exact ⟨v,TemporalBuiltin.listed listed,spread_ok built,log,hit,valid,
      TemporalHelpers.matches_check tested⟩

end JsProof.Test262.TemporalConstructorEvents
