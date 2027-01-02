import FlowClassStringSplitProbeArgs

/-! The extra argument trace can be erased for this expression
    language. The method read and every later conversion still share the
    same heap as the standard split implementation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitProbe.ProbeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine expectTrue Confirms effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect args_effect asText)
open StringSplit (splitFn splitKey Created)
open StringSplit.SplitFlow (load load_effect lookup_iff setup collect)

def invoke (r : V) (args : List Expr) : Code (List Text) :=
  (load r splitKey).bind fun
  | .normal f => insist (decide (f = splitFn)) (enter r args)
  | _ => .blocked "missing split method"

theorem invoke_effect (r args h) :
    effect (invoke r args) h =
      effect (StringSplit.SplitFlow.invoke r (.plain (sep args)) (limit args)) h := by
  rw [invoke,StringSplit.SplitFlow.invoke,sequence,sequence]
  cases effect (load r splitKey) h with
  | none => rfl
  | some out =>
    rcases out with ⟨(f|_|_),t⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases decide (f = splitFn) with
    | false => rfl
    | true => exact enter_effect r args t

theorem invoke_iff {h r args xs w} :
    Runs machine (invoke r args) h xs w ↔ Called h r args xs w := by
  rw [Flow.Linear.runs_iff,invoke_effect,← Flow.Linear.runs_iff,StringSplit.SplitFlow.invoke_iff]
  exact ⟨called,fun ⟨t,u,s,m,read,_,gate,converted,valid,split⟩ =>
    ⟨t,u,s,m,read,gate,converted,valid,split⟩⟩

theorem extra_inert (r x y rest h) :
    effect (invoke r (x::y::rest)) h = effect (invoke r [x,y]) h := by
  rw [invoke_effect,invoke_effect]
  rfl

end JsProof.Test262.StringSplitProbe.ProbeFlow
