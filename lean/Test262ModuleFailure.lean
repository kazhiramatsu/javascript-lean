import Test262ModuleFailureObject

/-!
A successful proof identifies the linked module, derives the object's
fresh identity from an arbitrary starting heap, and follows delivery to
the first catch. Even the fresh allocation in the deep comparison
leaves the identity thrown on the second read unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleFailure
open Modules (File)
open Objects (ObjectId)

inductive Delivery (e : Literal) (id : ObjectId) (s : Store) : Origin → Store → Prop where
  | direct {x k} :
      s.node id = some e.record →
      (s.allocate e.record).2.node (s.allocate e.record).1 = some e.record →
      (s.allocate e.record).1 ≠ id →
      Delivery e id s (.twice x k) (s.allocate e.record).2
  | early {x y} :
      (s.node id).bind (·.own e.key) = some (.fresh e.payload) →
      (Jobs.caught id).map (fun r => (r.1,Jobs.finish r.2)) = some (id,true) →
      Delivery e id s (.early x y) s
  | late {x y} :
      (s.node id).bind (·.own e.key) = some (.fresh e.payload) →
      (do
        let (err,jobs) ← Jobs.caught id
        let (ns,last) ← Jobs.forward jobs s.nodes.length
        return (err,ns,Jobs.finish last)) = some (id,s.nodes.length,true) →
      Delivery e id s (.late x y) s

theorem delivered (e : Literal) {s : Store} {id}
    (h : s.node id = some e.record) (o : Origin) : ∃ u, Delivery e id s o u := by
  have field : (s.node id).bind (·.own e.key) = some (.fresh e.payload) := by
    rw [h]
    exact Objects.Object.own_put _ _ _
  cases o with
  | twice =>
    have ne : (s.allocate e.record).1 ≠ id := by
      intro bad
      rw [← bad,s.allocate_fresh] at h
      contradiction
    exact ⟨_,.direct h (s.node_allocate _) ne⟩
  | early => exact ⟨_,.early field (Jobs.caught_identity id)⟩
  | late => exact ⟨_,.late field (Jobs.forward_identity id _)⟩

structure Execution (p : Program) (s : Store) (id : ObjectId) (t : Cache) (u : Store) : Prop where
  firstThrow : Thrown p s id t
  comparison : Delivery p.entry.expected id t.state p.entry.origin u
  secondThrow : demand (.name p.entry.key) (raise p.thrown) {t with state := u} =
      (.error id,{t with state := u})
  same : Async.Value.same (.object id) (.object id) = true

def check (async : Bool) (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  return ModuleSourceBinding.unique files && decide (p.entry.origin.dynamicImport = async) &&
    decide p.prepared && decide (p.thrown = p.entry.expected)

structure Verified (async : Bool) (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  distinct : ModuleSourceBinding.unique files = true
  metadata : p.entry.origin.dynamicImport = async
  linked : Linked p
  runs : ∀ s, ∃ id t u, Execution p s id t u

def Pass (async : Bool) (files : List File) := ∃ p, Verified async files p

theorem sound {async files} (ok : check async files = true) : Pass async files := by
  unfold check at ok
  simp only [Id.run,pure] at ok
  split at ok
  next p parsed =>
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨distinct,mode⟩,ready⟩,same⟩ := ok
    have graph := prepared ready
    refine ⟨p,Read.decoded parsed,distinct,mode,graph,?_⟩
    intro s
    have thrown := graph.allocation s
    obtain ⟨u,test⟩ := delivered p.thrown thrown.object p.entry.origin
    conv at test => arg 1; rw [same]
    exact ⟨_,_,u,thrown,test,thrown.propagates _ u,(Async.Value.same_iff _ _).mpr rfl⟩
  · contradiction

theorem Execution.unique {p s i j t t' u u'}
    (a : Execution p s i t u) (b : Execution p s j t' u') : i = j ∧ t = t' := by
  have h := a.firstThrow.enters.symm.trans b.firstThrow.enters
  cases h
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleFailure
