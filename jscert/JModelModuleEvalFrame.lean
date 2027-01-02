import JModelModuleEvalText
import FlowDynamicActiveRequest

/-!
Host compilation permission is explicit. A successful direct eval
pushes the inner environment, allocates a new capability using the
active Script, then pops precisely that frame. A refused string cannot
produce a successful execution of this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.EvalFrame
open Test262 Test262.DynamicEval
open Values (Text)
open DynamicActive (Batch)
open Flow (Runs)
open Flow.Linear (machine effect insist)
abbrev Stack := List Context
abbrev Permission := Context → Text → Bool
abbrev Code := DynamicActiveComposition.Code Stack
variable {c : Context} {s t : Batch} {rest frames : Stack} {path units : Text}
  {permit : Permission} {result : Returned}

def issue (path : Text) : Code Returned :=
  .read fun (stack,_) =>
    match stack with
    | active :: caller :: tail =>
      (DynamicActiveComposition.capability (.literal path) DynamicReuse.ordinary.options).bind
        fun id => .read fun (_,t) => .write (caller::tail,t)
          (.done ⟨caller,active.script,.promise id,t⟩)
    | _ => .blocked "missing direct eval frame"

theorem inner (path : Text) (c : Context) (s : Batch) (rest : Stack) :
    effect (issue path) (push c :: c :: rest,s) =
      some (response c s path,c::rest,(response c s path).calls) := by
  rw [issue,effect]
  dsimp only
  rw [Flow.Linear.sequence,DynamicActiveComposition.capability_eq]
  rfl

def direct (permit : Permission) (units : Text) : Code Returned :=
  .read fun (stack,s) =>
    match stack with
    | [] => .blocked "no active script"
    | c::rest =>
      insist (permit c units) <|
        (EvalText.expression units).bind fun path => .write (push c :: c :: rest,s) (issue path)

theorem direct_iff :
    Runs machine (direct permit units) (c::rest,s) result (frames,t) ↔
      permit c units = true ∧ (∃ path, DynamicEval.Code units path ∧ result = response c s path) ∧
        frames = c::rest ∧ t = result.calls := by
  rw [direct,Runs.read_iff]
  dsimp only
  cases allowed : permit c units with
  | false => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
  | true =>
    change Runs machine (Flow.Plan.bind _ _) _ _ _ ↔ _
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨name,world,parsed,ran⟩
      obtain ⟨source,rfl⟩ := EvalText.expression_iff.mp parsed
      rw [Runs.write_iff,Flow.Linear.runs_iff,inner] at ran
      cases ran
      exact ⟨rfl,⟨_,source,rfl⟩,rfl,rfl⟩
    · rintro ⟨_,⟨name,h,rfl⟩,rfl,rfl⟩
      exact ⟨name,(c::rest,s),EvalText.expression_iff.mpr ⟨h,rfl⟩,
        Runs.write_iff.mpr (Flow.Linear.runs_iff.mpr (inner _ _ _ _))⟩

theorem denied (bad : permit c units = false) :
    ¬ Runs machine (direct permit units) (c::rest,s) result (frames,t) := by
  intro run
  have ok := (direct_iff.mp run).1
  rw [bad] at ok; cases ok

theorem returned_iff :
    Runs machine (direct permit units) (c::rest,s) result (c::rest,result.calls) ↔
    permit c units = true ∧ perform c s units = some result := by
  rw [direct_iff]
  constructor
  · rintro ⟨ok,⟨path,source,rfl⟩,_⟩
    exact ⟨ok,(resumed source c s).steps⟩
  · rintro ⟨ok,performed⟩
    obtain ⟨path,h⟩ := iff_result.mp performed
    have same := Option.some.inj (performed.symm.trans (resumed h.source c s).steps)
    exact ⟨ok,⟨path,h.source,same⟩,rfl,rfl⟩

theorem context (ran : Runs machine (direct permit units) (c::rest,s) result (frames,t)) :
    ∃ path, Evaluated c s units path result ∧ frames = c::rest ∧
      result.referrer = c.script ∧ t.tasks.fresh = s.tasks.fresh+1 ∧
      ∀ i, i < s.tasks.fresh → t.tasks.lookup i = s.tasks.lookup i := by
  obtain ⟨_,⟨path,src,rfl⟩,rfl,rfl⟩ := direct_iff.mp ran
  have h := resumed src c s
  exact ⟨path,h,rfl,h.owner,h.fresh,h.previous⟩

end JsProof.JSCert.Registered.EvalFrame
