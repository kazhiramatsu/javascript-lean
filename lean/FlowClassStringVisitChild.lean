import FlowClassStringVisitParent

/-! A successful constructor read determines the instance prototype. Its allocation and named local binding are part of the same continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

def child (c : Child) (base : ObjectId) : Code ObjectId :=
  (constructor c base).bind (instanceOf c base)

theorem child_iff {c base h i t} :
    Runs machine (child c base) h i t ↔ Constructed c base h i t := by
  rw [child,Runs.bind_iff]
  constructor
  · rintro ⟨fn,w,one,two⟩
    obtain ⟨old,r,made,wrote⟩ := constructor_iff.mp one
    obtain ⟨u,v,read,alloc,rfl⟩ := instance_iff.mp two
    have fresh := u.allocate_fresh (Factory.instanceNode base)
    have placed := u.node_allocate (Factory.instanceNode base)
    rw [alloc] at fresh placed
    exact ⟨fn,old,r,_,w,u,v,made,Factory.initial made _,rfl,wrote,read,alloc,
      ⟨base,u,read,alloc,fresh,placed⟩,placed,rfl⟩
  rintro ⟨fn,old,r,_,w,u,v,made,_,rfl,wrote,read,alloc,_,_,rfl⟩
  exact ⟨fn,w,constructor_iff.mpr ⟨old,r,made,wrote⟩,
    instance_iff.mpr ⟨u,v,read,alloc,rfl⟩⟩

theorem construct_iff {c base h i t} : construct c base h = some (i,t) ↔ Constructed c base h i t := by
  refine ⟨constructed,?_⟩
  rintro ⟨fn,old,r,_,w,u,v,made,_,rfl,wrote,read,alloc,_,_,rfl⟩
  rw [construct,made]
  refine Assign.bind_some_iff.mpr ⟨w,Member.write_iff.mpr wrote,
    Assign.bind_some_iff.mpr ⟨(base,u),Factory.read_iff.mpr read,?_⟩⟩
  dsimp only
  rw [ite_eq_left rfl,alloc]
  rfl

end JsProof.Test262.StringVisit.VisitFlow
