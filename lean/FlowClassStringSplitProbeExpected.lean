import FlowClassStringSplitProbeCall

/-! After loading a result entry the reference expression may call
    the subject's toString. Preserve that call's heap and returned text. -/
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

def expected (r : V) : Element → Code Datum
  | .literal d => .done d
  | .subject =>
    match r with
    | .primitive (.text s) => .done (.text s)
    | _ => .blocked "not a string"
  | .asText =>
    (load r Conversion.toStringKey).bind fun
    | .normal fn =>
      (StringCalls.ArgumentFlow.methods.call fn r []).bind fun
      | .normal (.primitive (.text s)) => .done (.text s)
      | _ => .blocked "expected a string result"
    | _ => .blocked "missing toString method"

theorem expected_effect (r e h) : effect (expected r e) h = e.eval h r := by
  cases e with
  | literal => rfl
  | subject =>
    rcases r with d|_|_ <;> try rfl
    cases d <;> rfl
  | asText =>
    rw [expected,Element.eval]
    apply receiving (load_effect r Conversion.toStringKey h)
    rintro (fn|_|_) t <;> try rfl
    apply receiving (effect_of_implements (StringCalls.ArgumentFlow.models.call fn r []) t)
    rintro (v|_|_) u <;> try rfl
    rcases v with d|_|_ <;> try rfl
    cases d <;> rfl

theorem expected_iff {h r e d t} :
    Runs machine (expected r e) h d t ↔ Expected h r e d t := by
  rw [Flow.Linear.runs_iff,expected_effect]
  refine ⟨StringSplitProbe.expected,?_⟩
  intro seen
  cases seen with
  | literal | subject => rfl
  | asText first second =>
    rw [Element.eval,lookup_iff.mpr first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [second]
    rfl

theorem sized_iff {h r n b} : Bound.holds h r n b = true ↔ Sized h r n b := by
  refine ⟨sized,?_⟩
  intro yes
  cases yes with
  | constant => exact decide_eq_true rfl
  | subject read eq => rw [Bound.holds,read]; exact decide_eq_true eq

end JsProof.Test262.StringSplitProbe.ProbeFlow
