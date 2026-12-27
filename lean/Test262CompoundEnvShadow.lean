import Test262CompoundEnvPlan

/-!
A non-strict direct eval with a single numeric var creates an inner
cell during the RHS. The return statement performs a new lookup.
PutValue still targets the outer variable selected before the eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)

def Shadow.plan (test : Shadow) : Plan :=
  ⟨context false unsupported,[.frame 1,.frame 0],test.update.op,
    evalRhs test.source test.update.rhs,put initial "outer" test.update.old⟩

def Shadow.check (test : Shadow) : Option World := do
  let (owner,v,t) ← test.plan.step
  guard (decide (owner = .frame 0))
  let (.normal (),u) ← test.plan.actions.write t owner v | none
  let inside ← readReturned u
  guard (ObjectBox.strict inside test.expectedInner)
  let outside ← load u 0
  guard (ObjectBox.strict outside test.expectedOuter)
  return u

def Shadow.Passed (test : Shadow) (h : World) : Prop :=
  ∃ v t inside outside, test.plan.Ready (.frame 0) v t ∧
    test.plan.actions.write t (.frame 0) v = some (.normal (),h) ∧
    readReturned h = some inside ∧ ObjectBox.strict inside test.expectedInner = true ∧
    load h 0 = some outside ∧ ObjectBox.strict outside test.expectedOuter = true

variable {test : Shadow} {h t : World} {source : Text} {value arg : V}

theorem eval_iff :
    evalRhs source arg h none = some (.normal value,t) ↔
      ∃ initializer, Read.inner source = some initializer ∧ load h 1 = none ∧
        value = arg ∧ t = put (put h "inner" .undef) "inner" initializer := by
  constructor
  · intro ok
    rw [evalRhs] at ok
    obtain ⟨n,parsed,more⟩ := unpack ok
    obtain ⟨_,fresh,rest⟩ := unpack more
    obtain ⟨⟨result,u⟩,set,done⟩ := unpack rest
    change some (Objects.Completion.normal (),put (put h "inner" .undef) "inner" n) = _ at set
    cases set; cases done
    have eq := guarded fresh
    cases e : load h 1 with
    | none => exact ⟨n,parsed,rfl,rfl,rfl⟩
    | some v => rw [e] at eq; cases eq
  · rintro ⟨n,parsed,fresh,rfl,rfl⟩
    rw [evalRhs,parsed,fresh]; rfl

theorem returned_inner (h : World) (n v : V) :
    readReturned (put (put h "inner" n) "outer" v) = some n := rfl

theorem shadow_iff : test.check = some h ↔ test.Passed h := by
  rw [Shadow.check]
  constructor
  · intro ok
    obtain ⟨⟨owner,v,t⟩,prepared,next⟩ := unpack ok
    obtain ⟨_,ownerEq,next⟩ := unpack next
    have eq := of_decide_eq_true (guarded ownerEq)
    cases eq
    obtain ⟨⟨status,u⟩,set,next⟩ := unpack next
    cases status with
    | typeError | throwValue => cases next
    | normal val =>
      cases val
      obtain ⟨inside,get,next⟩ := unpack next
      obtain ⟨_,a,next⟩ := unpack next
      obtain ⟨outside,read,next⟩ := unpack next
      obtain ⟨_,b,done⟩ := unpack next
      cases done
      exact ⟨_,_,_,_,ready_iff.mp prepared,set,get,guarded a,read,guarded b⟩
  · rintro ⟨v,t,inside,outside,prepared,set,get,a,read,b⟩
    refine repack (ready_iff.mpr prepared) (repack (require_eq rfl) (repack set
      (repack get (repack (x := ()) ?_ (repack read (repack (x := ()) ?_ rfl))))))
    · rw [a]; rfl
    · rw [b]; rfl

theorem Shadow.Passed.distinct (ok : test.Passed h) :
    ∃ v before initializer, test.plan.Executed (.normal v,h) ∧
      load before 1 = none ∧ Read.inner test.source = some initializer ∧
      test.plan.rhs before none = some (.normal test.update.rhs,
        put (put before "inner" .undef) "inner" initializer) ∧
      load h 0 = some v := by
  obtain ⟨v,u,_,_,ready,set,_⟩ := ok
  have executed := ready.written set
  obtain ⟨_,_,before,_,_,_,_,right,_⟩ := ready
  obtain ⟨n,parsed,fresh,rfl,rfl⟩ := eval_iff.mp right
  change store u 0 v = _ at set
  rw [store] at set
  obtain ⟨_,_,done⟩ := unpack set
  cases done
  exact ⟨v,before,n,executed,fresh,parsed,right,rfl⟩
end JsProof.Test262.CompoundEnv
