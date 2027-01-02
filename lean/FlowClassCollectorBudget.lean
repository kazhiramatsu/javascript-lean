import FlowClassCollectorMeasure

/-! Finite runs from the initialized matcher fit the checker's budget. No termination hypothesis is made for arbitrary input patterns. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

theorem covers {m} (small : Safe q.bound) (finite : PostTest.Ran (Step q) h why t)
    (known : Layout q h n) (room : Room q h n m) :
    Runs machine (loop true q (m+1)) h why t ∧ ∃ pos, Layout q t pos := by
  induction finite generalizing n m with
  | stop last =>
    obtain ⟨layout,step⟩ := live_step known small last
    exact ⟨Runs.bind_iff.mpr ⟨.exit _,_,step,.done⟩,_,layout⟩
  | next first tail ih =>
    obtain ⟨k,rfl,nextRoom⟩ := decrease known first tail room
    obtain ⟨layout,step⟩ := live_step known small first
    obtain ⟨more,final⟩ := ih layout nextRoom
    exact ⟨Runs.bind_iff.mpr ⟨.again,_,step,more⟩,final⟩

theorem budget (small : Safe p.bound) (ready : Prepared p i h)
    (finite : PostTest.Ran (Step (start p).1) h why t) :
    Runs machine (loop true (start p).1 (fuel p)) h why t ∧ ∃ pos, Layout (start p).1 t pos := by
  obtain ⟨known,zero⟩ := prepared_layout ready
  have safe : Safe (start p).1.bound := small
  have input : (start p).1.input = p.input := rfl
  have bound : (start p).1.bound = p.bound := rfl
  rw [fuel]
  cases kind : p.bound with
  | none =>
    apply covers safe finite known
    rw [Room,bound,kind,input]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq (Nat.zero_add _).symm)
  | some k =>
    apply covers safe finite known
    rw [Room,bound,kind,zero]
    exact Nat.le_of_eq (Nat.zero_add _).symm

end JsProof.Test262.RegExpCollect.CollectionFlow
