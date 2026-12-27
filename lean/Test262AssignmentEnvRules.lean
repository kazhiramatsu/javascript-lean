import Test262AssignmentEnvPlan

/-!
Deleting a with binding recreates it on the original object. Inserting
a new property or executing a var declaration cannot redirect an older
frame reference. The inner and outer values survive together.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Context Record Resolves resolve_iff)
open CompoundEnv (Outer property unsupported load context)

variable {u : World} {p : Plan} {id : ObjectId} {v : V} {source : Text}

theorem Plan.Saved.recreated (ok : p.Saved u) (mode : p.step = .drop id v)
    (owner : p.before = .object id true) :
    ∃ t obj, Search t id property t.nodes.length none ∧
      Set ctx.calls t id property p.result (.object id) t.nodes.length (.normal true,u) ∧
      u.node id = some obj ∧ obj.own property = some (.fresh p.result) := by
  obtain ⟨h,t,_,_,effect,_,_,set⟩ := ok
  rw [mode] at effect
  rw [owner] at set
  obtain ⟨_,_,_,_,gone,ext⟩ := effect
  obtain ⟨o,node,absent⟩ : ∃ o, t.node id = some o ∧ o.own property = none := by
    generalize t.nodes.length = fuel at gone
    cases gone with
    | missing n k _ | parent n k _ _ => exact ⟨_,n,k⟩
  rw [node] at ext
  change Objects.Compound.Env.putBinding ctx t id p.result = _ at set
  rw [Objects.Compound.Env.sloppy_deleted rfl gone] at set
  have created : Set ctx.calls t id property p.result (.object id) t.nodes.length
      (.normal true,t.setNode id (o.put property (.fresh p.result))) :=
    ⟨none,gone,.absent (.create node absent ext)⟩
  rw [show Key.string ctx.name = property from rfl,set_iff.mp created] at set
  cases set
  exact ⟨_,_,gone,created,Heap.node_setNode node _,Object.own_put ..⟩

theorem frame_store {t : World} (write :
    Objects.Compound.Env.write ctx t (.frame 0) v = some (.normal (),u)) :
    u = put t "outer" v := by
  change CompoundEnv.store t 0 v = _ at write
  rw [CompoundEnv.store] at write
  obtain ⟨_,_,done⟩ := unpack write
  cases done
  rfl

theorem Plan.Saved.created (ok : p.Saved u) (mode : p.step = .insert id v)
    (owner : p.before = .frame 0) :
    ∃ h t o, Objects.Assignment.Executes (innerWrite id v) h (.normal v,t) ∧
      u.node id = some o ∧ o.own property = some (.fresh v) ∧ load u 0 = some p.result := by
  obtain ⟨h,t,_,_,effect,_,_,set⟩ := ok
  rw [mode] at effect
  rw [owner] at set
  obtain ⟨nested,o,node,slot⟩ := effect
  rw [frame_store set]
  exact ⟨h,t,o,nested,node,slot,rfl⟩

theorem Plan.Saved.eval (ok : p.Saved u) (mode : p.step = .declare source)
    (owner : p.before = .frame 0) :
    ∃ h init, Read.inner source = some init ∧ load h 1 = none ∧
      u = put (installEval h init) "outer" p.result ∧
      CompoundEnv.readReturned u = some (init.getD .undef) ∧ load u 0 = some p.result := by
  obtain ⟨h,t,_,_,effect,_,_,set⟩ := ok
  rw [mode] at effect
  rw [owner] at set
  obtain ⟨init,parsed,fresh,rfl⟩ := effect
  rw [frame_store set]
  refine ⟨h,init,parsed,fresh,rfl,?_⟩
  cases init <;> exact ⟨rfl,rfl⟩
end JsProof.Test262.AssignmentEnv
