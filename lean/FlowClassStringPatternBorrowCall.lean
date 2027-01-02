import FlowClassStringPatternBorrowEntry
import FlowClassStringReplaceArguments
import FlowClassStringArguments

/-! An immediate Boolean argument uses the closed-call evaluator.
    The saved regexp invokes its symbol method on the uncoerced
    receiver. Plain replacement uses text conversion followed by
    the same application schedule as a direct primitive call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternBorrow.BorrowFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked assign assign_effect assigned)
open PrimitiveHome (key)
open Values (Text Number)

open Flow.NormalResult (require require_iff)
open StringPattern.PatternFlow (evaluate evaluate_iff convert convert_iff)
open StringCalls.ArgumentFlow (input input_effect)
open StringReplace.ReplaceFlow (application invocation)

def operand : Argument → Code StringPattern.Pattern
  | .saved => .done .localVar
  | .bool b now =>
    let x := if now then StringCalls.Input.immediate (some (.flag b))
      else .plain (.simple (.atom (.datum (.flag b))))
    (input x).bind fun
    | .primitive d => .done (.primitive d)
    | _ => .blocked "non-primitive argument"

theorem operand_iff {a h x t} :
    Flow.Runs machine (operand a) h x t ↔ Evaluated h a ∧ x = a.pattern ∧ t = h := by
  rw [Flow.Linear.runs_iff]
  have exactValue : effect (operand a) h = some (a.pattern,h) := by
    cases a with
    | saved => rfl
    | bool b now =>
      rw [operand]
      dsimp only
      rw [sequence,input_effect]
      cases now <;> rfl
  rw [exactValue]
  constructor
  · intro ok; cases ok; exact ⟨evaluated ..,rfl,rfl⟩
  rintro ⟨_,rfl,rfl⟩; rfl

def invokePlan (f : Frame) : Method → Arguments → Code V
  | .pattern m,.pattern a => (operand a).bind fun x =>
    require (evaluate m f.prior f.receiver x)
  | .replace,.replace d e => (convert f.receiver).bind fun s =>
    (application false (fun _ => []) (app s d e)).bind fun u => .done (.primitive (.text u))
  | _,_ => .blocked "argument shape"

theorem invoke_iff {f m a h v t} :
    Flow.Runs machine (invokePlan f m a) h v t ↔ Invoked f h m a v t := by
  constructor
  · intro ran
    cases m <;> cases a
    · obtain ⟨_,_,eval,matchCall⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨arg,rfl,rfl⟩ := operand_iff.mp eval
      exact .pattern arg (evaluate_iff.mp (require_iff.mp matchCall))
    · cases ran
    · cases ran
    obtain ⟨_,_,cast,rest⟩ := Flow.Runs.bind_iff.mp ran
    obtain ⟨_,_,replace,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done
    obtain ⟨ok,rfl⟩ := invocation.mp replace
    exact .replace (convert_iff.mp cast) ok
  intro ok
  cases ok with
  | pattern arg run =>
    exact .bind (operand_iff.mpr ⟨arg,rfl,rfl⟩) (require_iff.mpr (evaluate_iff.mpr run))
  | replace cast rep =>
    exact .bind (convert_iff.mpr cast) (.bind (invocation.mpr ⟨rep,rfl⟩) .done)

end JsProof.Test262.StringPatternBorrow.BorrowFlow
