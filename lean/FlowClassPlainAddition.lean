import FlowClassPlainExact
import FlowClassStringPatternAddition
import FlowClassStringCallbackRun

/-! The callback receives match, offset and input. Converting the offset
    and each binary addition are distinct operations in source order. -/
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

open StringPattern.PatternFlow (convert convert_iff)
open StringPatternTemplate.TemplateFlow (plus plus_iff)

def evaluate (m : Text) (n : Values.Number) (s : Text) : Body → Code Text
  | .offset suffix => (convert (number n)).bind fun digits => plus digits (text suffix)
  | .joined => (plus m (number n)).bind fun x => plus x (text s)

theorem evaluation_iff {m n s b h v t} :
    Runs machine (evaluate m n s b) h v t ↔ Evaluated h m n s b v t := by
  constructor
  · intro ran
    cases b with
    | offset =>
      obtain ⟨_,_,first,last⟩ := Flow.Runs.bind_iff.mp ran
      exact .offset (convert_iff.mp first) (plus_iff.mp last)
    | joined =>
      obtain ⟨_,_,first,last⟩ := Flow.Runs.bind_iff.mp ran
      exact .joined (plus_iff.mp first) (plus_iff.mp last)
  intro body
  cases body with
  | offset cast add => exact .bind (convert_iff.mpr cast) (plus_iff.mpr add)
  | joined lhs rhs => exact .bind (plus_iff.mpr lhs) (plus_iff.mpr rhs)

theorem evaluate_effect (m n s b h) : effect (evaluate m n s b) h = Body.eval b h m n s := by
  apply Flow.Linear.effect_of_implements (f := fun t => Body.eval b t m n s)
  intro x v u
  dsimp only
  rw [evaluation_iff]
  refine ⟨?_,evaluated⟩
  intro ok
  cases ok with
  | offset cast add =>
    rw [Body.eval,StringPatternPair.PairFlow.converted_exact cast]
    exact Strings.Plus.add_iff.mpr add
  | joined lhs rhs =>
    rw [Body.eval,Strings.Plus.add_iff.mpr lhs]
    exact Strings.Plus.add_iff.mpr rhs

end JsProof.Test262.StringReplacePlain.PlainFlow
