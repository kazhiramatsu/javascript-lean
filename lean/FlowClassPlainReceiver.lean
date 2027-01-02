import FlowClassPlainConvert

/-! A receiver may be evaluated through a user-supplied coercion method.
    Preserve all state changes before resolving the replace reference. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

open StringScripts.StringFlow (operand operand_effect)

def subject : Subject → Code Frame
  | .literal s => .done (receiver (text s))
  | .returned s => (iife (.text s)).bind fun x => .done (receiver x)
  | .convert d b => cast (.primitive d) b
  | .ordinary m b => (operand m.object).bind fun x => cast x b
  | .borrowed => StringPatternBorrow.BorrowFlow.boxFrame .replace .boolean

theorem subject_iff {h a f u} : Runs machine (subject a) h f u ↔ Received h a f u := by
  constructor
  · intro got
    cases a with
    | literal => cases got; exact .literal
    | returned =>
      obtain ⟨_,_,first,last⟩ := Flow.Runs.bind_iff.mp got
      cases last
      exact .returned (iife_iff.mp first)
    | convert => exact .convert (cast_iff.mp got)
    | ordinary =>
      obtain ⟨_,_,call,rest⟩ := Flow.Linear.joined.mp got
      rw [operand_effect] at call
      exact .ordinary call (cast_iff.mp rest)
    | borrowed => exact borrowed_iff.mp got
  intro ready
  cases ready with
  | literal => exact .done
  | returned yes => exact .bind (iife_iff.mpr yes) .done
  | convert ok => exact cast_iff.mpr ok
  | ordinary call ok =>
    exact .bind (Flow.Linear.runs_iff.mpr ((operand_effect ..).trans call)) (cast_iff.mpr ok)
  | borrowed a b c => exact borrowed_iff.mpr (.borrowed a b c)

end JsProof.Test262.StringReplacePlain.PlainFlow
