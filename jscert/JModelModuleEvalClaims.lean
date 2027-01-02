import Test262DynamicEval
import FlowModuleLiveFile

/-!
Each assertion performs a live namespace read. A scalar mismatch
counts as a visited assertion and ends the traversal immediately.
A missing supported value blocks rather than producing a verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.EvalClaims
open Test262 Test262.DynamicEval
open DynamicArgument (Namespace Claim)
open ModuleLiveComposition (Code)
open Flow (Runs)
open Flow.Linear (machine effect)
variable {m : Namespace} {c : Claim} {cs : List Claim} {v : Verdict}

def inspect (m : Namespace) (c : Claim) : Code Bool :=
  (ModuleLiveComposition.member m.db c.key (.space m.src.name)).bind fun
  | .value (.scalar d) => .done (Harness.same d c.expected)
  | _ => .blocked "expected scalar export"

theorem inspect_eq :
    effect (inspect m c) m.slots = (DynamicEval.compare m c).map (fun b => (b,m.slots)) := by
  rw [inspect,Flow.Linear.sequence,ModuleLiveComposition.member_eq,DynamicEval.compare,
    Namespace.read]
  cases ModuleLive.member m.db m.slots c.key (.space m.src.name) with
  | none => rfl
  | some r =>
    cases r with
    | raised => rfl
    | value v => cases v <;> rfl

def compareAll (m : Namespace) : List Claim → Code Verdict
  | [] => .done ⟨0,true⟩
  | c :: cs => (inspect m c).bind fun ok =>
    if ok then (compareAll m cs).bind fun v => .done ⟨v.count+1,v.passed⟩
    else .done ⟨1,false⟩

theorem compare_eq :
    effect (compareAll m cs) m.slots = (observe m cs).map (fun v => (v,m.slots)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [compareAll,Flow.Linear.sequence,inspect_eq,observe]
    cases DynamicEval.compare m c with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        change effect (Flow.Plan.bind (compareAll m cs) _) _ = _
        rw [Flow.Linear.sequence,ih]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases observe m cs <;> rfl

theorem compare_iff :
    Runs machine (compareAll m cs) m.slots v m.slots ↔ observe m cs = some v := by
  rw [Flow.Linear.runs_iff,compare_eq]
  cases observe m cs with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun eq => by cases eq; rfl,fun eq => by cases eq; rfl⟩

theorem all_iff :
    Runs machine (compareAll m cs) m.slots ⟨cs.length,true⟩ m.slots ↔ All m cs :=
  compare_iff.trans success_iff

theorem first_wrong {d : Values.Datum} (got : m.read c.key = some (.value (.scalar d)))
    (different : d ≠ c.expected) (rest : List Claim) :
    Runs machine (compareAll m (c::rest)) m.slots ⟨1,false⟩ m.slots :=
  compare_iff.mpr (wrong got different rest)

end JsProof.JSCert.Registered.EvalClaims
