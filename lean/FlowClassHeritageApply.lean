import FlowClassDefaultConstruct
import FlowClassHeritageBuild

/-! Compose the selected superclass call with the original argument
    list and newTarget. Only a successful superclass lookup reaches
    the nested constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassBuild.BuildFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassDefault (Build parent same_heap defaultBuild default_iff)

def forward (child id : ObjectId) (callee : List V → ObjectId → Code ObjectId)
    (args : List V) (target : ObjectId) : Code ObjectId :=
  .read fun h =>
  match (parent child h).1 with
  | .ok actual => insist (decide (actual = id)) (callee args target)
  | .error _ => .blocked "missing superclass"

theorem forward_effect {callee : List V → ObjectId → Code ObjectId} {call : Build}
    (runs : ∀ vs nt s, effect (callee vs nt) s = call s vs nt)
    (child id args target h) :
    effect (forward child id callee args target) h = defaultBuild child id call h args target := by
  have exactResult : ∀ i t, effect (forward child id callee args target) h = some (i,t) ↔
      defaultBuild child id call h args target = some (i,t) := by
    intro i t
    rw [default_iff,forward,effect]
    constructor
    · intro ok
      cases found : (parent child h).1 with
      | error _ => rw [found] at ok; cases ok
      | ok actual =>
        rw [found] at ok
        dsimp only at ok
        cases same : decide (actual = id) with
        | false => rw [same] at ok; cases ok
        | true =>
          rw [same] at ok
          cases of_decide_eq_true same
          exact ⟨same_heap found,args,rfl,(runs args target h).symm.trans ok⟩
    · rintro ⟨found,vs,result,ran⟩
      change some args = some vs at result
      cases result
      rw [found]
      dsimp only
      rw [decide_eq_true rfl]
      exact (runs args target h).trans ran
  cases first : effect (forward child id callee args target) h with
  | some pair =>
    cases pair
    exact ((exactResult ..).mp first).symm
  | none =>
    cases second : defaultBuild child id call h args target with
    | none => rfl
    | some pair =>
      cases pair
      have bad := (exactResult ..).mpr second
      rw [first] at bad
      cases bad

def found (id : ObjectId) (k : Key) (wanted : Found) : Code Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup id k h.nodes.length).bind fun actual =>
    insist (decide (actual = some wanted)) (.done ())

theorem found_effect (id k wanted h) :
    effect (found id k wanted) h =
      if decide (search h id k h.nodes.length = some (some wanted)) then some ((),h) else none := by
  rw [found,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..)]
  cases search h id k h.nodes.length with
  | none => rfl
  | some actual =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    by_cases yes : actual = some wanted
    · subst actual
      rw [decide_eq_true rfl,decide_eq_true rfl]
      rfl
    · rw [decide_eq_false yes,decide_eq_false (fun eq => yes (Option.some.inj eq))]
      rfl

end JsProof.Test262.ClassBuild.BuildFlow
