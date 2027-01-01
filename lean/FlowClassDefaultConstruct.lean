import FlowClassDefaultBody

/-! Compile a chain of class and bound constructors. The default
    forwards the original argument list, an explicit super call
    projects arguments, and binding changes newTarget only when
    the bound function itself was the target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def build : Class → List V → ObjectId → Code ObjectId
  | .base _ code,args,target => constructBase code args target
  | .derived cls superclass mode,args,target =>
    .read fun h =>
    match (parent cls.ctor h).1 with
    | .ok id =>
      insist (decide (id = superclass.id)) <|
      fetch (mode.project args) fun vs =>
        build superclass vs target
    | .error _ => .blocked "missing superclass"
  | .bound id superclass prepend,args,target =>
    .read fun _ => build superclass (prepend ++ args) (bindTarget id superclass.id target)

variable {cls : Class} {h w : World} {args : List V} {target self : ObjectId}

theorem builds_iff : effect (build cls args target) h = some (self,w) ↔
    Creates h cls args target self w := by
  induction cls generalizing args target with
  | base layout code =>
    rw [build,base_effect]
    constructor
    · intro ran; exact .base layout (built_iff.mp ran)
    · intro got; cases got with | base _ ran => exact built_iff.mpr ran
  | derived layout superclass mode ih =>
    rw [build,effect]
    constructor
    · intro ran
      cases found : (parent layout.ctor h).1 with
      | error _ => rw [found] at ran; cases ran
      | ok id =>
        rw [found] at ran
        dsimp only at ran
        cases equal : decide (id = superclass.id) with
        | false => rw [equal] at ran; cases ran
        | true =>
          rw [equal] at ran
          cases of_decide_eq_true equal
          cases got : mode.project args with
          | none => rw [got] at ran; cases ran
          | some vs =>
            rw [got] at ran
            exact .derived (same_heap found) got (ih.mp ran)
    · intro got
      cases got with
      | derived found projected built =>
        rw [found,projected]
        dsimp only
        rw [decide_eq_true rfl]
        exact ih.mpr built
  | bound id superclass prepend ih =>
    rw [build,effect]
    constructor
    · intro ran; exact .bind (ih.mp ran)
    · intro got; cases got with | bind ran => exact ih.mpr ran

theorem build_effect (cls : Class) (args target h) :
    effect (build cls args target) h = cls.build h args target := by
  cases ran : effect (build cls args target) h with
  | some r =>
    cases r
    exact (creates_iff.mpr (builds_iff.mp ran)).symm
  | none =>
    cases produced : cls.build h args target with
    | none => rfl
    | some r =>
      cases r
      have yes := builds_iff.mpr (creates_iff.mp produced)
      rw [ran] at yes
      cases yes

theorem build_iff :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (build cls args target) h)
      (Flow.VM.start (.done self) w) ↔ Creates h cls args target self w :=
  Flow.Linear.trace_iff.trans builds_iff

end JsProof.Test262.ClassDefault.DefaultFlow
