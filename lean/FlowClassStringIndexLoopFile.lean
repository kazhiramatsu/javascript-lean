import FlowClassStringLoopCycle

/-! Relate the closed-form check to the full run from construction
    through every search. A wrong prediction already fails the first
    iteration with a true loop guard. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringIndexLoop.WindowFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)
open StringCalls (ops)
open StringCalls.LoopFlow (obtainMethod applied)
open Strings.Series (Generated Sum Singleton units answer fromCode)
variable {s q : Text} {p : Program} {k n i : Nat}

open StringCalls.ArgumentFlow (input input_effect)

def construct (s : Text) : Code V :=
  input (.string true (StringCalls.Parser.datum (.text s)))

theorem constructed (valid : Text.Representable s) :
    Runs machine (construct s) initial receiver (heap s) :=
  Flow.Linear.runs_iff.mpr ((input_effect ..).trans (created valid).1)

def program (p : Program) : Code Unit :=
  (construct p.subject).bind fun boxed =>
  (expectTrue (decide (boxed = receiver))).bind fun _ =>
  cycle p p.low 0 p.count

theorem program_iff {t} (ok : Valid p) :
    Runs machine (program p) initial () t ↔ Iterations p 0 ∧ t = heap p.subject := by
  rw [program,Runs.bind_iff]
  have run := cycle_iff (k:=0) (n:=p.count) (t:=t) ok (Nat.zero_add _)
  constructor
  · rintro ⟨_,_,made,rest⟩
    obtain ⟨rfl,rfl⟩ := StringCalls.LoopFlow.fixed made (constructed ok.subject)
    obtain ⟨_,_,same,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,rfl⟩ := (Confirms.test ..).run.mp same
    exact run.mp tail
  exact fun steps => ⟨_,_,constructed ok.subject,
    .bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩) (run.mpr steps)⟩

def Complete (p : Program) :=
  Valid p ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨valid,_,ran⟩
    exact ⟨valid,listed,created valid.subject,installed _,
      ((program_iff valid).mp (Flow.VM.execution_iff.mp ran)).1⟩
  rintro ⟨valid,_,_,_,steps⟩
  exact ⟨valid,_,Flow.VM.execution_iff.mpr ((program_iff valid).mpr ⟨steps,rfl⟩)⟩

theorem accepted : Complete p ↔ check p = true := complete_iff.trans check_iff.symm

theorem first_rejection (valid : Valid p) (bad : check p = false) :
    (Number.ofNat p.low).lt (.ofNat p.high) = true ∧
    ∀ t, ¬ Runs machine (test p p.low 0) (heap p.subject) () t := by
  obtain ⟨guard,fail⟩ := first_failure valid bad
  have first : 0 < p.count := Nat.sub_pos_of_lt valid.2.2.1
  exact ⟨guard,fun _ ran => fail ((test_iff valid first).mp ran).1⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringIndexLoop.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringIndexLoop.WindowFlow
