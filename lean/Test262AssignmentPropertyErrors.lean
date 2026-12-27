import Test262AssignmentPropertyRealm

/-!
Throwing key expressions, throwing RHS calls and throwing toString
methods have distinct positions. Check the constructor identity on the
post-throw heap and carry that heap to the next assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentProperty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Hooks Expression Raw)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)
open Objects.Assignment (Actions Executes)

structure Plan where
  scope : Scope
  start : World
  hooks : Hooks State
  index : Expression State
  rhs : Expression State

def Plan.actions (strict : Bool) (p : Plan) :=
  p.scope.assign strict p.hooks p.index p.rhs

def Plan.run (strict : Bool) (p : Plan) :=
  Objects.Assignment.run (p.actions strict) p.start

def Plan.Executed (strict : Bool) (p : Plan) :=
  Executes (p.actions strict) p.start

def Trial.plan (h : World) (trial : Trial) : Option Plan := do
  let right := CompoundAccess.raiseError trial.rhs
  if let some tag := trial.base then
    let (base,u) := tag.make h
    let (index,hooks,t) := trial.property.make u
    return ⟨.ordinary base,t,hooks,index,right⟩
  let (index,hooks,t) := trial.property.make h
  let (scope,u) ← instanceMethod t
  return ⟨scope,u,hooks,index,right⟩

def Trial.check (strict : Bool) (h : World) (trial : Trial) : Option World := do
  let p ← trial.plan h
  matchError trial.expected (← p.run strict)

def Trial.Passed (strict : Bool) (h : World) (trial : Trial) (t : World) : Prop :=
  ∃ p out, trial.plan h = some p ∧ p.Executed strict (out,t) ∧ Matches trial.expected (out,t)

variable {p : Plan} {strict : Bool} {h t : World} {out : Outcome State V} {trial : Trial}

theorem exec_iff : p.run strict = some out ↔ p.Executed strict out := Objects.Assignment.run_iff

theorem trial_iff : trial.check strict h = some t ↔ trial.Passed strict h t := by
  unfold Trial.check
  constructor
  · intro ok
    obtain ⟨plan,built,more⟩ := unpack ok
    obtain ⟨⟨result,last⟩,ran,err⟩ := unpack more
    obtain ⟨seen,rfl⟩ := CompoundAccess.matches_iff.mp err
    exact ⟨plan,result,built,exec_iff.mp ran,seen⟩
  · rintro ⟨plan,result,built,ran,seen⟩
    exact repack built (repack (exec_iff.mpr ran) (CompoundAccess.matches_iff.mpr ⟨seen,rfl⟩))

theorem index_before_rhs {e : V} (bad : p.index p.start = some (.throwValue e,t)) :
    ∀ rhs, ({p with rhs := rhs}).run strict = some (.throwValue e,t) := by
  intro rhs
  obtain ⟨scope,start,hooks,index,right⟩ := p
  cases scope with
  | ordinary => exact Objects.Assignment.Property.index_throw rfl bad
  | method => exact Objects.Assignment.Super.index_throw bad

def Scope.Ready (h : World) : Scope → Prop
  | .ordinary _ => True
  | .method home _ => ∃ o, h.node home = some o

theorem rhs_before_key {key error : V} (got : p.index p.start = some (.normal key,h))
    (ready : p.scope.Ready h) (bad : p.rhs h = some (.throwValue error,t)) :
    ∀ hooks, ({p with hooks := hooks}).run strict = some (.throwValue error,t) := by
  intro hooks
  obtain ⟨scope,start,ops,index,right⟩ := p
  cases scope with
  | ordinary => exact Objects.Assignment.Property.rhs_throw rfl got bad
  | method =>
    obtain ⟨o,node⟩ := ready
    exact Objects.Assignment.Super.rhs_throw got node bad
end JsProof.Test262.AssignmentProperty
