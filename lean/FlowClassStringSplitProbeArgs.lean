import FlowClassStringLink
import FlowClassStringSplitRun
import Test262StringSplitProbe

/-! Evaluate the whole argument list after method resolution. Only
    the first two results enter the split algorithm. Later arguments are
    inert in this grammar, but their evaluation still has a trace. -/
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

def evaluate (xs : List Expr) : Code (List V) := Flow.Events.compile input (xs.map Expr.code)

theorem argument_effect (xs h) :
    effect (evaluate xs) h = some (arguments xs,h) :=
  (args_effect _ h).trans (StringCalls.CallFlow.arguments_iff.mpr (evaluated xs h))

theorem every_argument (xs h) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (evaluate xs) h)
      (Flow.VM.start (.done (arguments xs)) h) := Flow.Linear.trace_iff.mpr (argument_effect xs h)

def unpack : List V → Code (Datum × Datum)
  | [] => .done (.undef,.undef)
  | [.primitive x] => .done (x,.undef)
  | .primitive x :: .primitive y :: _ => .done (x,y)
  | _ => .blocked "unexpected split arguments"

theorem unpacked (xs h) :
    effect (unpack (arguments xs)) h = some ((sep xs,limit xs),h) := by
  rcases xs with _|⟨_,_|_⟩ <;> rfl

def enter (r : V) (args : List Expr) : Code (List Text) :=
  (evaluate args).bind fun vs => (unpack vs).bind fun values =>
    (setup r (.plain values.1) values.2).bind fun _ =>
      (asText r).bind fun
      | .normal s => collect s (.plain values.1) values.2
      | _ => .blocked "abrupt split subject conversion"

theorem enter_effect (r args h) : effect (enter r args) h =
    effect ((setup r (.plain (sep args)) (limit args)).bind fun _ =>
      (asText r).bind fun
      | .normal s => collect s (.plain (sep args)) (limit args)
      | _ => .blocked "abrupt split subject conversion") h := by
  rw [enter,sequence,argument_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,unpacked]
  rfl

end JsProof.Test262.StringSplitProbe.ProbeFlow
