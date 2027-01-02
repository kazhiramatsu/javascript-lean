import FlowClassStringPatternCall
import Test262StringPatternSearch

/-! The right operand can perform a second search. Feed it the exact
    heap of the first, and thread its own heap through subsequent rows. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternSearch.SearchFlow
open Objects StringPattern
open Flow.Linear (machine expectTrue Confirms)
open StringPattern.PatternFlow (setup setup_iff request request_iff)
open StringScripts.StringFlow (Code)
open Values (Number)

def operand (f : Frame) : Operand → Code Number
  | .fixed n => .done n
  | .search p => (request .search f p).bind fun
    | .primitive (.number n) => .done n
    | _ => .blocked "search did not return a number"

theorem operand_iff {f a h n t} :
    Flow.Runs machine (operand f a) h n t ↔ Evaluated f h a n t := by
  constructor
  · intro ran
    cases a with
    | fixed => cases ran; exact .fixed
    | search =>
      obtain ⟨v,u,call,result⟩ := Flow.Runs.bind_iff.mp ran
      cases v with
      | primitive d =>
        cases d <;> cases result
        exact .search (request_iff.mp call)
      | _ => cases result
  intro proof
  cases proof with
  | fixed => exact .done
  | search call => exact .bind (request_iff.mpr call) .done

def row (f : Frame) (r : Row) : Code Unit :=
  (operand f (.search r.actual)).bind fun a =>
    (operand f r.expected).bind fun b => expectTrue (a.strictEqual b)

theorem rows_iff {f rs h t} :
    Flow.Runs machine (Flow.Series.compile (row f) rs) h () t ↔ Runs f h rs t := by
  induction rs generalizing h with
  | nil =>
    constructor
    · intro hit; cases hit; exact .done
    intro done; cases done; exact .done
  | cons r rs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,head,rest⟩
      obtain ⟨a,v,first,next⟩ := Flow.Runs.bind_iff.mp head
      obtain ⟨b,w,second,last⟩ := Flow.Runs.bind_iff.mp next
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp last
      exact .step (operand_iff.mp first) (operand_iff.mp second) yes (ih.mp rest)
    intro proof
    cases proof with
    | step first second yes tail =>
      exact ⟨_,.bind (operand_iff.mpr first)
        (.bind (operand_iff.mpr second) ((Confirms.test ..).run.mpr ⟨yes,rfl⟩)),ih.mpr tail⟩

def program (p : Program) : Code Unit :=
  (setup p.setup).bind fun f => Flow.Series.compile (row f) p.rows

def Complete (p : Program) :=
  p.rows ≠ [] ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ne,t,trace⟩
    obtain ⟨f,h,init,rows⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    exact ⟨ne,f,h,t,setup_iff.mp init,rows_iff.mp rows⟩
  rintro ⟨ne,f,h,t,init,rows⟩
  exact ⟨ne,t,Flow.VM.execution_iff.mpr (.bind (setup_iff.mpr init) (rows_iff.mpr rows))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ StringPatternSearch.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,w⟩ => ⟨ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨ts,p,l,r,w⟩ => ⟨ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringPatternSearch.SearchFlow
