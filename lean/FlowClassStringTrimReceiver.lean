import FlowClassStringTrimResult
import FlowClassStringDeclaration
import Test262StringTrimTypes

/-! The error constructor and prototype are resolved before allocation. For an arguments object, first create the callee and its prototype, then install the mode-specific callee descriptor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

def require (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  (RegExpMatch.AccessFlow.load i k).bind fun got => expectTrue (decide (got = v))

theorem require_iff {i k v h t} :
    Runs machine (require i k v) h () t ↔ Get getter h i k (.object i) 3 (.normal v,t) := by
  rw [require,Flow.Linear.joined,← StringMutation.read_iff]
  constructor
  · rintro ⟨w,u,read,step⟩
    obtain ⟨same,eq⟩ := (Confirms.test ..).run.mp step
    cases of_decide_eq_true same
    cases eq
    exact (RegExpMatch.AccessFlow.load_effect ..).symm.trans read
  intro hit
  exact ⟨v,t,(RegExpMatch.AccessFlow.load_effect ..).trans hit,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def create (strict : Bool) : Source → Code ObjectId
  | .error m =>
    (require 36 (key "Error") (.object 39)).bind fun _ =>
    (require 39 (key "prototype") (.object 40)).bind fun _ =>
      allocate (error m)
  | .args xs =>
    StringOverride.OverrideFlow.allocate.bind fun pair =>
      allocate (args strict pair.1 xs)

theorem allocated_iff {o h i t} :
    Runs machine (allocate o) h i t ↔ h.allocate o = (i,t) := by
  rw [Flow.Linear.runs_iff]
  exact ⟨Option.some.inj,congrArg some⟩

theorem create_iff {strict source i t} :
    Runs machine (create strict source) initial i t ↔ build strict source = (i,t) := by
  cases source with
  | error m =>
    rw [create,Runs.bind_iff]
    constructor
    · rintro ⟨_,u,one,next⟩
      obtain ⟨_,v,two,alloc⟩ := Runs.bind_iff.mp next
      have first := Objects.get_iff.mp (require_iff.mp one)
      cases Option.some.inj (first.symm.trans (Objects.get_iff.mp error_links.1))
      have second := Objects.get_iff.mp (require_iff.mp two)
      cases Option.some.inj (second.symm.trans (Objects.get_iff.mp error_links.2))
      exact allocated_iff.mp alloc
    intro made
    exact ⟨(),initial,require_iff.mpr error_links.1,
      .bind (require_iff.mpr error_links.2) (allocated_iff.mpr made)⟩
  | args xs =>
    rw [create,Runs.bind_iff]
    constructor
    · rintro ⟨⟨fn,p⟩,u,made,alloc⟩
      rw [build,StringOverride.OverrideFlow.allocate_iff.mp made]
      exact allocated_iff.mp alloc
    intro made
    exact ⟨_,_,StringOverride.OverrideFlow.allocate_iff.mpr rfl,allocated_iff.mpr made⟩

theorem built_iff {strict source i t} :
    Runs machine (create strict source) initial i t ↔ Built strict source i t := by
  rw [create_iff]
  refine ⟨built,?_⟩
  intro run
  cases run with
  | error _ _ made _ _ => exact made
  | args fn made _ _ => rw [build,fn.2]; exact made

end JsProof.Test262.StringTrimTypes.TypesFlow
