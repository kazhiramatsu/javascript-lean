import FlowClassStampCall
import FlowClassStampAllocate
import FlowClassStampData

/-! The base constructor can replace its freshly allocated receiver with
    a caller-supplied argument or proxy before derived fields are installed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)

abbrev Construction := Task (Objects.Completion ObjectId)

def runBase (fresh : ObjectId) (arg : Option ObjectId) : Ctor → Construction
  | .implicit => .done (.normal fresh)
  | .returnsArgument => .done (.normal (arg.getD fresh))
  | .beforeReturn method =>
    (executeMethod fresh method).bind fun outcome => .done (outcome.map (fun _ => fresh))
  | .capture key =>
    (readData fresh key).bind fun x =>
    .read fun w =>
    .write {w with heap := {w.heap with extra := {w.heap.extra with cell := x}}}
      (.done (.normal fresh))
  | .logProxy => (createProxy fresh true).bind fun proxy => .done (.normal proxy)
  | .forward _ => .blocked "unsupported base body"

theorem runBase_iff (fresh : ObjectId) (arg : Option ObjectId) (ctor : Ctor) :
    Implements machine (runBase fresh arg ctor) (fun w => Stamp.runBase w fresh arg ctor) := by
  intro w out t
  cases ctor with
  | implicit | returnsArgument => exact Implements.done _
  | forward => exact Implements.blocked _
  | beforeReturn method =>
    dsimp only [runBase,Stamp.runBase]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨result,after,called,last⟩
      have ok : Stamp.executeMethod w fresh method = some (result,after) :=
        (executeMethod_iff _ _).mp called
      cases last
      rw [ok]; rfl
    · intro ok
      obtain ⟨⟨_,_⟩,called,last⟩ := splitBind ok
      cases last
      exact ⟨_,_,(executeMethod_iff _ _).mpr called,.done⟩
  | capture key =>
    dsimp only [runBase,Stamp.runBase]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,start,last⟩
      obtain ⟨read,rfl⟩ := readData_iff.mp start
      rw [Runs.read_iff,Runs.write_iff] at last
      cases last
      rw [read]; rfl
    · intro ok
      obtain ⟨_,found,last⟩ := splitBind ok
      cases last
      exact ⟨_,_,readData_iff.mpr ⟨found,rfl⟩,.read (.write .done)⟩
  | logProxy =>
    dsimp only [runBase,Stamp.runBase]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,start,last⟩
      cases last
      rw [createProxy_iff.mp start]
    · intro ok; cases ok; exact ⟨_,_,createProxy_iff.mpr rfl,.done⟩

def baseCall (p : Stamp.Plan) : Construction :=
  (allocate {prototype := some p.prototype}).bind fun fresh =>
  (body (layer fresh p.base)).bind fun
  | .normal () => runBase fresh p.arg p.body
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem baseCall_iff (p : Stamp.Plan) :
    Implements machine (baseCall p) p.baseCall := by
  intro w out t
  rw [baseCall,allocate_bind,body_bind,Stamp.Plan.baseCall]
  dsimp only
  constructor
  · rintro ⟨status,h,start,last⟩
    have ran : installLayer _ _ _ = some (status,h) := (layer_iff _ _).mp start
    rw [ran]
    cases status with
    | normal => exact (runBase_iff _ _ _).mp last
    | _ => cases last; rfl
  · intro ok
    obtain ⟨⟨status,h⟩,ran,ok⟩ := splitBind ok
    refine ⟨status,h,(layer_iff _ _).mpr ran,?_⟩
    cases status with
    | normal => exact (runBase_iff _ _ _).mpr ok
    | _ => cases ok; exact .done

end JsProof.Test262.Classes.StampFlow
