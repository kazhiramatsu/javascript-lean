import Test262AssignmentPropertyErrors

/-!
The nested += must finish normally. Its post-state is passed to
PutValue on a nullish reference. The executed assignment and the
observation then have that very same heap.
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

def Scope.empty (h : World) : Scope → Bool
  | .ordinary v => decide (v = .undef) || decide (v = .primitive .null)
  | .method home _ => (h.node home).any (fun o => decide (o.prototype = none))

def Scope.Null (h : World) : Scope → Prop
  | .ordinary v => Lineage.Nullish v
  | .method home _ => ∃ o, h.node home = some o ∧ o.prototype = none

def Count.setup (trial : Count) : Option (Scope × V × World) := do
  let h := put ObjectBox.initial "count" (num trial.initial)
  match trial.target with
  | .member base =>
    let (v,t) := base.make h
    return (.ordinary v,str "prop",t)
  | .staticMethod index =>
    let (target,t) ← staticMethod h
    return (target,index,t)

def Count.add (trial : Count) := Compound.actions "count" (.literal (num trial.amount))

def Count.effect (trial : Count) : Expression State :=
  Objects.Compound.run trial.add (.binary .add)

def Count.outer (strict : Bool) (target : Scope) (index : V) (trial : Count) :=
  target.assign strict CompoundAccess.plain (constant index) trial.effect

def Count.check (trial : Count) : Option World := do
  let (target,_,h) ← trial.setup
  guard (target.empty h)
  let (.normal _,t) ← trial.effect h | none
  guard (decide (ObjectBox.lookup t "count" = some trial.expected))
  return t

def Count.Passed (strict : Bool) (trial : Count) (t : World) : Prop :=
  ∃ target index h result, trial.setup = some (target,index,h) ∧ target.Null h ∧
    Objects.Compound.Executes trial.add (.binary .add) h (.normal result,t) ∧
    Executes (trial.outer strict target index) h (.typeError,t) ∧
    ObjectBox.lookup t "count" = some trial.expected

variable {h t : World} {strict : Bool} {trial : Count} {target : Scope}

theorem empty_iff : target.empty h = true ↔ target.Null h := by
  cases target with
  | ordinary =>
    rw [Scope.empty,Scope.Null,Lineage.Nullish,Bool.or_eq_true,decide_eq_true_iff,decide_eq_true_iff]
  | method home receiver =>
    rw [Scope.empty,Scope.Null]
    cases h.node home with
    | none =>
      constructor
      · intro ok; cases ok
      · rintro ⟨_,e,_⟩; cases e
    | some obj =>
      constructor
      · intro ok; exact ⟨obj,rfl,of_decide_eq_true ok⟩
      · rintro ⟨_,e,empty⟩; cases e; exact decide_eq_true empty

theorem effect_preserved {result : V} (empty : target.Null h)
    (rhs : Objects.Compound.Executes trial.add (.binary .add) h (.normal result,t))
    (index : V) : Executes (trial.outer strict target index) h (.typeError,t) := by
  have ran : trial.effect h = some (.normal result,t) := Objects.Compound.run_iff.mpr rhs
  apply Objects.Assignment.run_iff.mp
  cases target with
  | ordinary => exact Objects.Assignment.Property.null_after_rhs rfl rfl ran empty
  | method =>
    obtain ⟨_,node,absent⟩ := empty
    exact Objects.Assignment.Super.null_after_rhs rfl node absent ran

theorem count_iff : trial.check = some t ↔ trial.Passed strict t := by
  unfold Count.check
  constructor
  · intro ok
    obtain ⟨⟨scope,index,state⟩,start,more⟩ := unpack ok
    obtain ⟨_,absent,more⟩ := unpack more
    obtain ⟨⟨status,last⟩,ran,more⟩ := unpack more
    cases status with
    | normal result =>
      obtain ⟨_,seen,done⟩ := unpack more
      cases done
      have empty := empty_iff.mp (guarded absent)
      have action : Objects.Compound.Executes trial.add (.binary .add) state (.normal result,t) :=
        Objects.Compound.run_iff.mp ran
      exact ⟨scope,index,state,result,start,empty,action,effect_preserved empty action index,
        of_decide_eq_true (guarded seen)⟩
    | _ => cases more
  · rintro ⟨scope,index,state,result,start,empty,ran,_,seen⟩
    have valid : (guard (scope.empty state) : Option Unit) = some () := by
      rw [empty_iff.mpr empty];rfl
    exact repack start (repack valid (repack (Objects.Compound.run_iff.mpr ran)
      (repack (CompoundAccess.require_eq seen) rfl)))

theorem Count.Passed.nested (ok : trial.Passed strict t) :
    ∃ target index h before old rhs computed,
      trial.setup = some (target,index,h) ∧
      Executes (trial.outer strict target index) h (.typeError,t) ∧
      Compound.calculate .add before old rhs = some (.normal trial.expected,computed) ∧
      t = put computed "count" trial.expected := by
  obtain ⟨scope,index,state,result,setup,_,ran,outer,seen⟩ := ok
  obtain ⟨left,x,ref,old,y,arg,z,w,lhs,read,_,apply,set⟩ :=
    Objects.Compound.binary_success ran
  change Compound.resolve _ _ = _ at lhs
  unfold Compound.resolve at lhs
  obtain ⟨_,_,done⟩ := unpack lhs
  cases done
  change Compound.read _ _ = _ at read
  unfold Compound.read at read
  obtain ⟨_,_,done⟩ := unpack read
  cases done
  change Compound.write _ _ _ = _ at set
  unfold Compound.write at set
  obtain ⟨_,_,done⟩ := unpack set
  cases done
  have eq : result = trial.expected := Option.some.inj seen
  cases eq
  exact ⟨scope,index,state,z,old,arg,w,setup,outer,apply,rfl⟩
end JsProof.Test262.AssignmentProperty
