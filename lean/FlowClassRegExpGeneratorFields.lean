import FlowClassRegExpGeneratorObject
import Test262RegExpExecReuseRun

/-! The value and done reads are separate ordinary operations on
    the iterator result. Successful reads leave this heap unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.AdvanceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open Flow.ResultAllocation (Padding make exact_iff created_iff)
open RegExpExec (Request Phase)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
variable {op : RegExpExec.Ops State} {m : Flow.PatternProtocol.Methods State Empty Empty}
  {i : ObjectId} {q : Request} {phase : Phase} {h t : World} {r : Reply} {pad : Padding}

def read (id : ObjectId) (k : Key) (v : V) : Code Unit :=
  (Flow.OrdinaryAccess.get fire id k (.object id) 1).bind fun
  | .normal actual => expectTrue (decide (actual = v))
  | _ => .blocked "expected normal own property read"

theorem read_iff {k v} : Runs machine (read i k v) h () t ↔
    Get getter h i k (.object i) 1 (.normal v,h) ∧ t = h := by
  rw [read,Runs.bind_iff]
  constructor
  · rintro ⟨out,w,lookup,seen⟩
    cases out with
    | typeError | throwValue => cases seen
    | normal actual =>
      obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp seen
      cases of_decide_eq_true eq
      have found := Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff fires ..).mp lookup)
      obtain ⟨d,slot,got⟩ := found
      have same := RegExpExecReuse.preserved_read got
      cases same
      exact ⟨⟨d,slot,got⟩,rfl⟩
  rintro ⟨seen,rfl⟩
  exact ⟨_,_,(Flow.OrdinaryAccess.get_iff fires ..).mpr (Objects.get_iff.mp seen),
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def observe (r : Reply) (expected : Option ObjectId) (done : Bool) : Code Unit :=
  (expectTrue (r.check expected done)).bind fun _ =>
    (read r.id IteratorResult.valueKey (value expected)).bind fun _ =>
      read r.id IteratorResult.doneKey (.primitive (.flag done))

theorem observe_iff {expected done} :
    Runs machine (observe r expected done) r.heap () t ↔
      Observed r expected done ∧ t = r.heap := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,guard,rest⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp guard
    obtain ⟨result,flag⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨val,rfl⟩ := read_iff.mp first
    obtain ⟨fin,rfl⟩ := read_iff.mp last
    exact ⟨⟨of_decide_eq_true result,of_decide_eq_true flag,val,fin⟩,rfl⟩
  rintro ⟨ok,rfl⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ok.result,decide_eq_true ok.exhausted⟩,rfl⟩,
    .bind (read_iff.mpr ⟨ok.valueRead,rfl⟩) (read_iff.mpr ⟨ok.doneRead,rfl⟩)⟩

end JsProof.Test262.RegExpActions.AdvanceFlow
