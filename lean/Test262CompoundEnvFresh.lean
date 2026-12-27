import Test262CompoundEnv

/-!
Concrete refinement for a primitive RHS and primitive initial x.
The value returned after direct eval is the freshly introduced inner
initializer. The outer cell contains the binary operation result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)

theorem converted_unchanged {h t : World} {op : Binary} {x : Datum} {v : V}
    (step : Objects.Compound.Converted Compound.arithmetic op h (.primitive x) (.normal v,t)) :
    t = h := by
  cases step with
  | normal first next =>
    dsimp only [Conversion.Exotic.Converts] at first
    cases first
    rw [Objects.Compound.afterPrimitive] at next
    split at next
    · cases next; rfl
    · cases found : Compound.arithmetic.numeric (.primitive x) <;>
        rw [found] at next <;> cases next
      rfl

theorem primitive_unchanged {h t : World} {op : Binary} {x y : Datum} {v : V}
    (step : applyOp h op (.primitive x) (.primitive y) = some (.normal v,t)) : t = h := by
  obtain ⟨_,_,_,a,b,_⟩ := Compound.left_to_right step
  exact (converted_unchanged b).trans (converted_unchanged a)

theorem Shadow.Passed.values {test : Shadow} {h : World} {old right : Datum}
    (ok : test.Passed h) (lhs : test.update.old = .primitive old)
    (rhs : test.update.rhs = .primitive right) :
    ∃ n v, Read.inner test.source = some n ∧ test.plan.Executed (.normal v,h) ∧
      readReturned h = some n ∧ load h 0 = some v ∧
      ObjectBox.strict n test.expectedInner = true ∧
      ObjectBox.strict v test.expectedOuter = true := by
  obtain ⟨v,t,inside,outside,ready,set,get,a,read,b⟩ := ok
  have ran := ready.written set
  obtain ⟨s,first,y,arg,u,resolved,fetch,eval,op⟩ := ready
  have eq : some (Objects.Completion.normal (some (Record.frame 0)),test.plan.start) =
      some (.normal (some (.frame 0)),s) := Objects.Compound.Env.resolve_iff.mpr resolved
  cases eq
  change some (Objects.Completion.normal (Record.frame 0,test.update.old),test.plan.start)
    = some (.normal (_,first),y) at fetch
  cases fetch
  obtain ⟨n,parsed,_,value,after⟩ := eval_iff.mp eval
  rw [value,rhs,lhs] at op
  have pureOp := primitive_unchanged op
  subst t
  subst u
  change some (Objects.Completion.normal (),
      put (put (put test.plan.start "inner" .undef) "inner" n) "outer" v) =
    some (.normal (),h) at set
  cases set
  rw [returned_inner] at get
  cases get
  have outerEq : some v = some outside := read
  cases outerEq
  exact ⟨_,_,parsed,ran,rfl,rfl,a,b⟩

end JsProof.Test262.CompoundEnv
