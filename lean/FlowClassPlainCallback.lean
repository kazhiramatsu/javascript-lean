import FlowClassPlainAddition

/-! A function is invoked only with the three arguments of a plain
    search. Dispatch retains all abrupt completions of user code. -/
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

def callback (b : Body) : StringCallback.CallFlow.Port
  | [.primitive (.text m),.primitive (.number n),.primitive (.text s)] =>
    (evaluate m n s b).bind fun v => .done (.normal (text v))
  | _ => .blocked "unexpected replace arguments"

theorem implemented (b : Body) : StringCallback.CallFlow.Implements (callback b) b.callback := by
  intro h args
  rcases args with _|⟨a,xs⟩
  · rfl
  rcases a with d|_|_ <;> try rfl
  cases d <;> try rfl
  rcases xs with _|⟨n,ys⟩
  · rfl
  rcases n with e|_|_ <;> try rfl
  cases e <;> try rfl
  rcases ys with _|⟨s,zs⟩
  · rfl
  rcases s with f|_|_ <;> try rfl
  cases f <;> try rfl
  cases zs
  · rw [callback,sequence,evaluate_effect]
    rename_i m i t
    change _ = (Body.eval b h m i t >>= fun x => some (Objects.Completion.normal (text x.1),x.2))
    cases Body.eval b h m i t with
    | none => rfl
    | some v => cases v; rfl
  · rfl

def methods : Offered → Flow.StringProtocol.Methods State
  | .primitive _ => ⟨StringScripts.StringFlow.plain,StringSplit.SplitFlow.primitive⟩
  | .closure i b => StringCallback.CallFlow.methods i (callback b)

theorem models (offer : Offered) :
    Flow.StringProtocol.Models (methods offer) offer.ops := by
  cases offer with
  | closure fn b => exact StringCallback.CallFlow.models (implemented b) fn
  | primitive d =>
    refine ⟨StringScripts.StringFlow.plain_models,?_⟩
    intro v k h out t
    rw [Flow.Linear.runs_iff]
    exact (StringSplit.SplitFlow.primitive_effect v k h) ▸ Iff.rfl

end JsProof.Test262.StringReplacePlain.PlainFlow
