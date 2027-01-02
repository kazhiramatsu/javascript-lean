import FlowClassRegExpGeneratorDispatch

/-! Package the iterator result only after a normal return.
    A thrown completion does not create a value/done record. -/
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

def finish (p : Padding) (q : Request) :
    Objects.Completion (Option ObjectId) → Code Reply
  | .normal o =>
    (make p 0 (value o) o.isNone).bind fun id => .read fun w =>
      .done ⟨o,RegExpExec.continuation q (.normal o),id,w⟩
  | _ => .blocked "expected a normal iterator result"

theorem finish_iff {out} :
    Runs machine (finish pad q out) h r t ↔
      out = .normal r.result ∧ t = r.heap ∧
      r.phase = RegExpExec.continuation q (.normal r.result) ∧
      Runs machine (make pad 0 (value r.result) r.result.isNone) h r.id t := by
  constructor
  · intro ok
    cases out with
    | typeError | throwValue => cases ok
    | normal o =>
      obtain ⟨_,_,make,rest⟩ := Runs.bind_iff.mp ok
      rw [Runs.read_iff] at rest
      cases rest
      exact ⟨rfl,rfl,rfl,make⟩
  cases r
  rintro ⟨rfl,rfl,eq,ran⟩
  dsimp only at eq
  cases eq
  exact .bind ran (.read .done)

def resume (m : Flow.PatternProtocol.Methods State Empty Empty)
    (op : RegExpExec.Ops State) (id : ObjectId) (q : Request) (phase : Phase) (p : Padding) :
    Code Reply :=
  (enter m op id q phase).bind (finish p q)

theorem resume_iff :
    Runs machine (resume m op i q phase pad) h r t ↔
      t = r.heap ∧ r.phase = RegExpExec.continuation q (.normal r.result) ∧
        ∃ w, Runs machine (enter m op i q phase) h (.normal r.result) w ∧
          Runs machine (make pad 0 (value r.result) r.result.isNone) w r.id t := by
  rw [resume,Runs.bind_iff]
  constructor
  · rintro ⟨_,w,ran,fin⟩
    obtain ⟨rfl,same,phaseAt,made⟩ := finish_iff.mp fin
    exact ⟨same,phaseAt,w,ran,made⟩
  rintro ⟨same,phaseAt,w,ran,made⟩
  exact ⟨_,w,ran,finish_iff.mpr ⟨rfl,same,phaseAt,made⟩⟩

theorem any_result (ok : Flow.PatternProtocol.Models machine m op)
    (write : Flow.OrdinaryAccess.Dispatches machine fire op.setter) :
    (∃ p, Runs machine (resume m op i q phase p) h r t) ↔
      t = r.heap ∧ r.phase = RegExpExec.continuation q (.normal r.result) ∧
      ∃ a b, StringMethodLoan.Resolved advanceSite h (.object i) a ∧
        RegExpExec.Requested op q a phase (.normal r.result,b) ∧
        IteratorResult.Created b 0 (value r.result) r.result.isNone r.id r.heap := by
  constructor
  · rintro ⟨p,ran⟩
    obtain ⟨rfl,phaseAt,b,call,created⟩ := resume_iff.mp ran
    obtain ⟨a,seen,req⟩ := (enter_iff ok write).mp call
    exact ⟨rfl,phaseAt,a,b,seen,req,created_iff.mp ⟨p,created⟩⟩
  rintro ⟨rfl,phaseAt,a,b,seen,req,created⟩
  obtain ⟨p,made⟩ := created_iff.mpr created
  exact ⟨p,resume_iff.mpr
    ⟨rfl,phaseAt,b,(enter_iff ok write).mpr ⟨a,seen,req⟩,made⟩⟩

end JsProof.Test262.RegExpActions.AdvanceFlow
