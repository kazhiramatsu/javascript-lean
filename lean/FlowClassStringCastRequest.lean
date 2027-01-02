import FlowClassStringCastProtocol

/-! Resolve all three expressions first and keep the complete replacement
    trace. History relates entry to normal and abrupt exits alike. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCast.CastFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringCallback.CallFlow (observeResult observe_iff observes_iff)
open Values (Text)
variable {x y : Frame} {out : StringCallback.Trace}

def application (a : Application) : ProgramCode StringCallback.Trace :=
  (operand a.receiver).bind fun recv => (operand a.pattern).bind fun pat =>
    (operand a.replacement).bind fun extra => .read fun x =>
      heap.embed (Flow.CallReplacement.dispatch .es2025 (methods x.methods)
        (ops x.methods) ⟨a.mode,recv,pat,extra⟩)

theorem ran_iff {a : Application} : a.run x = some out ↔ Ran x a out := by
  refine ⟨ran,?_⟩
  rintro ⟨_,⟨_,_,_,lhs,pat,rhs,op⟩,_⟩
  rw [Application.run,lhs]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [pat];dsimp only [Option.bind_some]
  rw [rhs]
  exact Strings.Replacement.dispatch_iff.mpr op

theorem application_iff {a} : Flow.Runs machine (application a) x out y ↔
    Ran x a out ∧ y = {x with heap := out.heap} := by
  rw [application,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,w,first,rest⟩
    obtain ⟨recv,eq⟩ := operand_iff.mp first
    subst w
    obtain ⟨p,u,second,body⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨pat,eq⟩ := operand_iff.mp second
    subst u
    obtain ⟨e,t,third,last⟩ := Flow.Runs.bind_iff.mp body
    obtain ⟨rhs,eq⟩ := operand_iff.mp third
    subst t
    obtain ⟨_,op,rfl⟩ := heap.frame.mp (Flow.Runs.read_iff.mp last)
    obtain ⟨result,rfl⟩ := (Flow.CallReplacement.dispatched (supports x.methods)).mp op
    exact ⟨⟨StringReplace.listed _,⟨v,p,e,recv,pat,rhs,result⟩,history result⟩,rfl⟩
  rintro ⟨⟨_,⟨v,p,e,recv,pat,rhs,result⟩,_⟩,eq⟩
  exact ⟨_,_,operand_iff.mpr ⟨recv,rfl⟩,.bind (operand_iff.mpr ⟨pat,rfl⟩)
    (.bind (operand_iff.mpr ⟨rhs,rfl⟩) (.read (heap.frame.mpr
      ⟨_,(Flow.CallReplacement.dispatched (supports x.methods)).mpr ⟨result,rfl⟩,eq.symm⟩)))⟩

theorem history_kept {a} (hit : Flow.Runs machine (application a) x out y) :
    History x.heap y.heap ∧ y.methods = x.methods := by
  obtain ⟨ok,rfl⟩ := application_iff.mp hit
  exact ⟨ok.effects,rfl⟩

end JsProof.Test262.StringCast.CastFlow
