import FlowClassStringReplaceBinding

/-! Use the same stateful command sequence with both budget policies.
    The file statements bind the raw lexing boundary and the parsed
    statements in their original order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplace.ReplaceFlow
open Objects
open Objects.Strings.Replacement
open Values (Text Datum)
open Flow.Linear (Code effect sequence machine fetch insist Confirms expectTrue)
open Flow.Linear.Query (Reads)
open Flow.TextReplacement (findAll indices fill filled)
variable {W : Type}

def TraceFrom (limited : Bool) (env : Env) (p : Program) (t : Env) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command limited) p) env) (Flow.VM.start (.done ()) t)

theorem trace_iff {env p t} : TraceFrom false env p t ↔ Runs env p t := by
  rw [TraceFrom,Flow.VM.execution_iff]
  induction p generalizing env with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    intro ran; cases ran; exact .done
  | cons s ss ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,tail⟩
      exact .next (command_iff.mp head) (ih.mp tail)
    intro ok
    cases ok with
    | next head tail => exact ⟨_,command_iff.mpr head,ih.mpr tail⟩

theorem run_iff {env p t} : TraceFrom true env p t ↔ run env p = some t := by
  rw [TraceFrom,Flow.VM.execution_iff]
  induction p generalizing env with
  | nil =>
    rw [Flow.Series.empty,run]
    exact ⟨fun h => congrArg some h,fun h => Option.some.inj h⟩
  | cons s ss ih =>
    rw [Flow.Series.cons,run]
    constructor
    · rintro ⟨u,head,tail⟩
      rw [command_checked.mp head]
      exact ih.mp tail
    intro ok
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact ⟨u,command_checked.mpr head,ih.mpr tail⟩

def Complete (p : Program) := calls p = true ∧ ∃ t, TraceFrom false [] p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨yes,t,trace⟩ => ⟨yes,t,trace_iff.mp trace⟩,
    fun ⟨yes,t,proof⟩ => ⟨yes,t,trace_iff.mpr proof⟩⟩

def Trace (p : Program) (t : Env) := calls p = true ∧ TraceFrom true [] p t

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨t,yes,trace⟩
    rw [run_iff.mp trace]
    exact ⟨yes,rfl⟩
  rintro ⟨yes,ran⟩
  cases eq : run [] p with
  | none => rw [eq] at ran; cases ran
  | some t => exact ⟨t,yes,run_iff.mpr eq⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringReplace.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

def CheckedPass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Trace p t

theorem checked_iff {strict effective} :
    CheckedPass strict effective ↔
      ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
        parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨a,b,ts,p,t,l,r,w⟩
    exact ⟨a,b,ts,p,l,r,check_iff.mp ⟨t,w⟩⟩
  rintro ⟨a,b,ts,p,l,r,w⟩
  obtain ⟨t,trace⟩ := check_iff.mpr w
  exact ⟨a,b,ts,p,t,l,r,trace⟩

theorem CheckedPass.pass {strict effective}
    (ok : CheckedPass strict effective) : Pass strict effective := by
  obtain ⟨a,b,ts,p,l,r,w⟩ := checked_iff.mp ok
  exact pass_iff.mpr ⟨a,b,ts,p,l,r,verified w⟩

theorem checked_pass {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringLiteralScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : CheckedPass strict (script strict src) :=
  checked_iff.mpr ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,ok⟩

end JsProof.Test262.StringReplace.ReplaceFlow
