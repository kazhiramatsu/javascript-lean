import FlowClassRegExpAbruptRun

/-! Catch observes the actual thrown text with SameValue and
    leaves the heap returned by the abrupt conversion unchanged. -/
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

open RegExpArray.ArrayFlow (create)
open RegExpMatch.AccessFlow (path path_effect resolves)

def caught (expected : Text) : V → Code Unit
  | .primitive (.text actual) => expectTrue (Harness.same (.text actual) (.text expected))
  | _ => .blocked "expected a text exception"

def program (p : Program) : Code Unit :=
  (path symbols).bind fun _ =>
    ((create p.source).bind (attempt p)).bind (caught p.expected)

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem caught_iff {expected} : Runs machine (caught expected e) h () t ↔
    ∃ actual, e = .primitive (.text actual) ∧
      Harness.same (.text actual) (.text expected) = true ∧ t = h := by
  constructor
  · intro ok
    cases e with
    | object | symbol => cases ok
    | primitive d =>
      cases d <;> try cases ok
      exact ⟨_,rfl,(Confirms.test ..).run.mp ok⟩
  rintro ⟨_,rfl,same,rfl⟩
  exact (Confirms.test ..).run.mpr ⟨same,rfl⟩

theorem trace_iff {p} : Trace p t ↔
    ∃ actual, Executed p (.primitive (.text actual)) t ∧
      Harness.same (.text actual) (.text p.expected) = true := by
  rw [Trace,Flow.Linear.trace_iff,program,(path_effect ..).thenDo,
    ite_eq_left (resolves.mpr intrinsic),← Flow.Linear.runs_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,ran,finished⟩
    obtain ⟨actual,rfl,yes,rfl⟩ := caught_iff.mp finished
    exact ⟨actual,call_iff.mp (Flow.VM.execution_iff.mpr ran),yes⟩
  rintro ⟨actual,exec,yes⟩
  exact ⟨_,_,Flow.VM.execution_iff.mp (call_iff.mpr exec),
    caught_iff.mpr ⟨actual,rfl,yes,rfl⟩⟩

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨actual,ran,yes⟩ := trace_iff.mp trace
    exact ⟨actual,t,ran,yes⟩
  rintro ⟨actual,t,ran,yes⟩
  exact ⟨t,trace_iff.mpr ⟨actual,ran,yes⟩⟩

theorem complete_check {p} : Complete p ↔ check p = true := by
  rw [complete_iff]
  refine ⟨?_,verified⟩
  rintro ⟨actual,t,ran,yes⟩
  rw [check,call_result.mp (call_iff.mpr ran)]
  exact yes

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpThrow.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpThrow.AbruptFlow
