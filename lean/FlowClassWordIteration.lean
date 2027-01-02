import FlowClassWordRepeat
import Test262RegExpWordIterator

/-! Compose clone creation, the comparison, a separate next request,
    and the final assertions, in the same realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordIterator.WordFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpSteps.StepFlow (Schedule)
open RegExpWord (Started Compared Applied intrinsic launch)
open RegExpWord.WordFlow (double Twice twice_iff)
open RegExpIterator (initial clone)
open RegExpIterator.CloneFlow (generate generate_iff launched valid)
open Strings.WordPattern (Reply done)
open StringScripts (World)
variable {p : Program} {t : World}

def start (p : Program) : Plan Unit :=
  (generate .word p.subject p.global).bind fun _ => .done ()

theorem start_iff {r} :
    Runs machine (start p) initial () r ↔ Started p.global p.subject ∧ r = launched p.global := by
  constructor
  · intro ok
    obtain ⟨⟨c,id⟩,_,first,last⟩ := Runs.bind_iff.mp ok
    obtain ⟨got,rfl,rfl,rfl⟩ := generate_iff.mp first
    cases last
    exact ⟨RegExpWord.started p.global (Strings.allowed_iff.mp (valid got)),rfl⟩
  rintro ⟨built,rfl⟩
  exact .bind (generate_iff.mpr ⟨built.captured,rfl,rfl,rfl⟩) .done

def program (p : Program) (pads : Schedule) (last : Padding) : Plan Reply :=
  (start p).bind fun _ =>
  (heapCell.embed (double pads last intrinsic p.global p.subject p.tests)).bind fun reply =>
  (expectTrue (Harness.same .undef p.lastValue)).bind fun _ =>
  (expectTrue p.lastDone).bind fun _ => .done reply

def Trace (p : Program) (t : World) : Prop :=
  ∃ pads last r, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p pads last) initial) (Flow.VM.start (.done done) r) ∧ r.heap = t

theorem trace_iff : Trace p t ↔ Started p.global p.subject ∧
    Twice intrinsic p.global p.subject (launch p.global).2 p.tests t ∧
    Datum.undef = p.lastValue ∧ p.lastDone = true := by
  constructor
  · rintro ⟨pads,last,_,trace,rfl⟩
    obtain ⟨_,_,built,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    obtain ⟨fresh,rfl⟩ := start_iff.mp built
    obtain ⟨reply,_,compared,check⟩ := Runs.bind_iff.mp rest
    obtain ⟨w,run,rfl⟩ := heapCell.frame.mp compared
    obtain ⟨_,_,val,tail⟩ := Runs.bind_iff.mp check
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp val
    obtain ⟨_,_,flag,returned⟩ := Runs.bind_iff.mp tail
    obtain ⟨fin,rfl⟩ := (Confirms.test ..).run.mp flag
    cases returned
    exact ⟨fresh,⟨pads,last,run⟩,(Harness.same_iff ..).mp yes,fin⟩
  rintro ⟨fresh,⟨pads,last,run⟩,same,fin⟩
  exact ⟨pads,last,{launched p.global with heap := t},Flow.VM.execution_iff.mpr
    (.bind (start_iff.mpr ⟨fresh,rfl⟩) (.bind (heapCell.frame.mpr ⟨t,run,rfl⟩)
      (.bind ((Confirms.test ..).run.mpr ⟨(Harness.same_iff ..).mpr same,rfl⟩)
        (.bind ((Confirms.test ..).run.mpr ⟨fin,rfl⟩) .done)))),rfl⟩

end JsProof.Test262.RegExpWordIterator.WordFlow
