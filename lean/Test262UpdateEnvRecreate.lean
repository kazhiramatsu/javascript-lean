import Test262UpdateEnvPlan

/-!
A non-strict update recreates the property on the retained owner.
The outer binding is checked separately after leaving the with block.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)
open Objects.Compound.Env (Record Context)
open CompoundEnv (Outer initial property create callback context referenceError referenceMatch
  increment require_eq)


structure CreatePlan where
  plan : Plan
  inner : ObjectId
  outer : Record

def Recreate.plan (trial : Recreate) : CreatePlan :=
  let (outer,start) := trial.outer.make trial.original
  let (getter,scope,h) := create start true
  let c := context false (callback getter scope trial.update.old)
  ⟨⟨c,[.object scope true,outer],trial.update.op,h⟩,scope,outer⟩

def CreatePlan.compare (p : CreatePlan) (trial : Recreate) (h : World) : Option World := do
  let inner ← ObjectBox.read h p.inner property
  guard (ObjectBox.strict inner trial.expectedInner)
  let outer ← Outer.finish h p.outer
  guard (ObjectBox.strict outer trial.expectedOuter)
  return h

def CreatePlan.run (p : CreatePlan) (trial : Recreate) : Option World := do
  let (v,t) ← p.plan.deleted p.inner true
  guard ((t.node p.inner).any Object.extensible)
  let (.normal (),last) ← p.plan.actions.write t (.object p.inner true) v | none
  p.compare trial last

def CreatePlan.Passed (p : CreatePlan) (trial : Recreate) (h : World) : Prop :=
  ∃ v t, p.plan.Ready (.object p.inner true) v t ∧
    Search t p.inner (.string p.plan.context.name) t.nodes.length none ∧
    (t.node p.inner).any Object.extensible = true ∧
    p.plan.actions.write t (.object p.inner true) v = some (.normal (),h) ∧
    p.compare trial h = some h

theorem compare_same {p : CreatePlan} {trial : Recreate} {h t : World}
    (ok : p.compare trial h = some t) :
    t = h ∧ ∃ inner outer,
      ObjectBox.read h p.inner property = some inner ∧ ObjectBox.strict inner trial.expectedInner = true ∧
      Outer.finish h p.outer = some outer ∧ ObjectBox.strict outer trial.expectedOuter = true := by
  rw [CreatePlan.compare] at ok
  obtain ⟨_,inside,more⟩ := unpack ok
  obtain ⟨_,test,next⟩ := unpack more
  obtain ⟨_,outside,rest⟩ := unpack next
  obtain ⟨_,check,done⟩ := unpack rest
  cases done
  exact ⟨rfl,_,_,inside,guarded test,outside,guarded check⟩

theorem recreate_iff {p : CreatePlan} {trial : Recreate} {h : World} :
    p.run trial = some h ↔ p.Passed trial h := by
  rw [CreatePlan.run]
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,prepared,next⟩ := unpack ok
    obtain ⟨ready,gone⟩ := deleted_iff.mp prepared
    obtain ⟨_,openObject,next⟩ := unpack next
    obtain ⟨⟨status,u⟩,set,rest⟩ := unpack next
    cases status with
    | typeError | throwValue => cases rest
    | normal val =>
      cases val
      obtain ⟨eq,_⟩ := compare_same rest
      cases eq
      exact ⟨v,t,ready,gone,guarded openObject,set,rest⟩
  · rintro ⟨_,_,ready,gone,ext,set,compare⟩
    refine repack (deleted_iff.mpr ⟨ready,gone⟩) (repack (x := ()) ?_ (repack set compare))
    rw [ext]; rfl


theorem CreatePlan.Passed.recreated {p : CreatePlan} {trial : Recreate} {h : World}
    (sloppy : p.plan.context.strict = false) (ok : p.Passed trial h) :
    ∃ old v t o,
      p.plan.Prepared (.object p.inner true) old v t ∧
      p.plan.Executed (.normal (p.plan.op.returned old v),h) ∧
      Search t p.inner (.string p.plan.context.name) t.nodes.length none ∧
      Set p.plan.context.calls t p.inner (.string p.plan.context.name) v (.object p.inner)
        t.nodes.length (.normal true,h) ∧
      h.node p.inner = some o ∧ o.own (.string p.plan.context.name) = some (.fresh v) := by
  obtain ⟨v,t,ready,gone,ext,set,_⟩ := ok
  obtain ⟨old,prepared,run⟩ := ready.written set
  obtain ⟨o,node,absent⟩ : ∃ o, t.node p.inner = some o ∧
      o.own (.string p.plan.context.name) = none := by
    generalize t.nodes.length = fuel at gone
    cases gone with
    | missing n k _ | parent n k _ _ => exact ⟨_,n,k⟩
  rw [node] at ext
  change Objects.Compound.Env.putBinding p.plan.context t p.inner v = _ at set
  rw [Objects.Compound.Env.sloppy_deleted sloppy gone] at set
  have created : Set p.plan.context.calls t p.inner (.string p.plan.context.name) v
      (.object p.inner) t.nodes.length
      (.normal true,t.setNode p.inner (o.put (.string p.plan.context.name) (.fresh v))) :=
    ⟨none,gone,.absent (.create node absent ext)⟩
  rw [set_iff.mp created] at set
  cases set
  exact ⟨_,_,_,_,prepared,run,gone,created,Heap.node_setNode node _,Object.own_put ..⟩
end JsProof.Test262.UpdateEnv
