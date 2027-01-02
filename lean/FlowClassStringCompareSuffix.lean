import FlowClassStringCompareLoop

/-! The two lengths are followed by four observable prototype reads.
    A getter may have changed the world between any two of them. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseChecks.CasesFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain Converted conversion_iff invokePlan invoke_iff)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
variable {x y : Text} {i : Nat} {h t : World}

def absent (s : Text) (name : String) : Code Unit :=
  (Flow.OrdinaryAccess.get fire StringCalls.origin (PrimitiveHome.key name)
    (.primitive (.text s)) 3).bind fun got =>
    expectTrue (decide (got = .normal .undef))

theorem absent_iff {name} :
    Runs machine (absent x name) h () t ↔ Missing h x name t := by
  rw [absent,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,ok⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp ok
    rw [of_decide_eq_true eq] at read
    exact Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff fires ..).mp read)
  intro miss
  exact ⟨_,_,(Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp miss),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def chain (x y : Text) : Code Unit :=
  (measure x y).bind fun _ =>
  (absent x "index").bind fun _ =>
  (absent y "index").bind fun _ =>
  (absent x "input").bind fun _ =>
  absent y "input"

theorem chain_iff :
    Runs machine (chain x y) h () t ↔
    Measured x y ∧ ∃ a b c, Missing h x "index" a ∧ Missing a y "index" b ∧
      Missing b x "input" c ∧ Missing c y "input" t := by
  rw [chain,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,size,rest⟩
    obtain ⟨sz,rfl⟩ := measured_iff.mp size
    obtain ⟨_,a,first,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,b,second,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,c,third,last⟩ := Runs.bind_iff.mp rest
    exact ⟨sz,a,b,c,absent_iff.mp first,absent_iff.mp second,
      absent_iff.mp third,absent_iff.mp last⟩
  rintro ⟨sz,a,b,c,r,s,u,v⟩
  exact ⟨_,_,measured_iff.mpr ⟨sz,rfl⟩,.bind (absent_iff.mpr r) (.bind (absent_iff.mpr s)
    (.bind (absent_iff.mpr u) (absent_iff.mpr v)))⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
