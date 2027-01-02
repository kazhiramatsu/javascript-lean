import FlowClassExecRows

/-! The relational observation admits any witness of Created. The
    executable comparison always selects the unpadded allocation path. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecArguments.CallFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpExec (Phase)
open RegExpActions (Reply Handler Installed Returned Created Input)
open RegExpActions.ActionFlow (update update_iff table models installed_iff)
open RegExpActions.TurnFlow (Checks command command_iff)
open RegExpActions.AdvanceFlow (observe observe_iff)
open RegExpSteps.StepFlow (Schedule)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)
open StringScripts (World State)
open StringScripts.StringFlow (V Code allocate tick tick_effect basic basic_effect fires)
variable {h t : World} {x : Row} {s : Text} {r : Reply} {v : V} {b : Slots}
  {p : Program} {phase : Phase} {pad : Padding}

def Complete (p : Program) := ∃ pads t, Trace p pads t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨pads,t,ran⟩
    obtain ⟨built,loop⟩ := trace_iff.mp ran
    exact ⟨built,t,history_iff.mp ⟨pads,loop⟩⟩
  rintro ⟨built,t,ok⟩
  obtain ⟨pads,ran⟩ := history_iff.mpr ok
  exact ⟨pads,t,trace_iff.mpr ⟨built,ran⟩⟩

theorem exact_trace : Trace p [] t ↔ Strings.allowed p.input.subject = true ∧
    run p .active p.input.create.heap p.rows = some t := by
  rw [trace_iff,RegExpIterator.CloneFlow.created_iff,canonical_history]

theorem check_iff : (∃ t, Trace p [] t) ↔ check p = true := by
  constructor
  · rintro ⟨t,hit⟩
    obtain ⟨ok,done⟩ := exact_trace.mp hit
    rw [check,ok,done]
    rfl
  intro hit
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp hit
  cases eq : run p .active p.input.create.heap p.rows with
  | none => rw [eq] at seen;cases seen
  | some t => exact ⟨t,exact_trace.mpr ⟨valid,eq⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpExecArguments.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p [] t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,t,l,r,w⟩ := ok
  exact ⟨a,b,ts,p,l,r,[],t,w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpWordScan.lexCut a b body = .ok ts) (read : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,read,ok⟩

end JsProof.Test262.RegExpExecArguments.CallFlow
