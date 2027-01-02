import FlowClassRegExpAbruptOffset

/-! An optional earlier match may have advanced lastIndex and
    materialized captures. Start the throwing call on its final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpThrow.AbruptFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpCursor (Context Method)
open RegExpMatch.AccessFlow (checked check_effect assign assigned assign_effect)
open StringCast (Fields Registry Initialized)
open StringCast.CastFlow (initialized_iff loadPlan loadPlan_iff models conversion)
open Values (Text)
variable {c : Context} {m : Method} {x : StringCast.Frame} {h t : World}
  {e v : V} {s : Text} {fs : Fields}

open RegExpArray.ArrayFlow (command command_iff command_effect create create_effect)

def earlier (c : Context) : Option RegExpArray.Row → Code Unit
  | none => .done ()
  | some r => command c r

theorem prime_iff {prior} : Runs machine (earlier c prior) h () t ↔ Primed c h prior t := by
  cases prior with
  | none =>
    constructor
    · intro ok; cases ok; rfl
    intro eq; cases eq; exact .done
  | some => exact command_iff

theorem prime_result {prior} :
    Runs machine (earlier c prior) h () t ↔ prime c h prior = some t := by
  cases prior with
  | none =>
    constructor
    · intro ok; cases ok; rfl
    intro eq; cases eq; exact .done
  | some => exact Flow.Linear.Commands.exact_run (command_effect ..)

def attempt (p : Program) (c : Context) : Code V :=
  match p.site with
  | .input => input c p.method p.fields
  | .position prior s => (earlier c prior).bind fun _ => position c p.method p.fields s

def Call (p : Program) (e : V) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start ((create p.source).bind (attempt p)) initial)
    (Flow.VM.start (.done e) t)

theorem launch {p} :
    Call p e t ↔ Runs machine (attempt p (start p).1) (start p).2 e t := by
  rw [Call,Flow.Linear.trace_iff,sequence,create_effect,Flow.Linear.runs_iff]
  rfl

theorem call_iff {p} : Call p e t ↔ Executed p e t := by
  rw [launch,attempt,Executed]
  cases p.site with
  | input => exact input_iff
  | position prior s =>
    rw [Runs.bind_iff]
    exact ⟨fun ⟨_,w,a,b⟩ => ⟨w,prime_iff.mp a,position_iff.mp b⟩,
      fun ⟨w,a,b⟩ => ⟨(),w,prime_iff.mpr a,position_iff.mpr b⟩⟩

theorem call_result {p} : Call p e t ↔ execute p = some (e,t) := by
  refine ⟨?_,fun ok => call_iff.mpr (executed ok)⟩
  rw [launch,attempt,execute]
  cases p.site with
  | input => exact subject_iff.mp
  | position prior s =>
    intro ok
    obtain ⟨_,w,a,b⟩ := Runs.bind_iff.mp ok
    exact Assign.bind_some_iff.mpr ⟨w,prime_result.mp a,offset_iff.mp b⟩

end JsProof.Test262.RegExpThrow.AbruptFlow
