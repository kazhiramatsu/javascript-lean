import FlowClassPlainPropertyExact

/-! Recover each receiver conversion, the ordinary Boolean method borrow,
    and both forms of search argument from their semantic witnesses. -/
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

theorem string_iff {h x b f u} : Stringified h x b f u ↔ string h x b = some (f,u) := by
  refine ⟨?_,stringified⟩
  rintro ⟨read,s,t,v,cast,finish,rfl⟩
  rw [string,resolves.mpr read,StringPatternPair.PairFlow.converted_exact cast]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [StringPatternPair.PairFlow.finish_exact finish]
  rfl

theorem receive_iff {h a f u} : Received h a f u ↔ receive h a = some (f,u) := by
  refine ⟨?_,received⟩
  intro input
  cases input with
  | literal => rfl
  | returned ok =>
    rw [receive,ok.1]
  | convert ok => exact string_iff.mp ok
  | ordinary ev ok =>
    rw [receive,ev]
    exact string_iff.mp ok
  | borrowed read box saved =>
    rw [receive,resolves.mpr read,box]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [copy_exact.mp saved]
    rfl

theorem queried_iff {h q v t} : Queried h q v t ↔ query h q = (v,t) := by
  constructor
  · intro input
    cases input with
    | value => rfl
    | returned ok => exact ok.1
  intro eq
  have ok := queried h q
  rw [eq] at ok
  exact ok

end JsProof.Test262.StringReplacePlain.PlainFlow
