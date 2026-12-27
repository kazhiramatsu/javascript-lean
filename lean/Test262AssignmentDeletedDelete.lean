import Test262AssignmentDeletedRead

/-!
A plain delete checks the actual own data descriptor, removes only
that property and leaves an absent name on the complete prototype
chain. SetMutableBinding must then produce ReferenceError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDeleted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundEnv (increment property referenceMatch referenceError unsupported)
open CompoundAccess (require_eq)

def ctx := CompoundEnv.context true unsupported

def Program.prepare (p : Program) : Option (ObjectId × World) := do
  let h := put CompoundEnv.initial "count" (num p.count)
  if p.nested then return CompoundEnv.objectX h (.fresh p.old)
  let (id,t) := h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (fields,u) := ObjectBox.literalObject t [(key "configurable",flag true),(key "value",p.old)]
  let (.normal value,w) ← Objects.Properties.defineProperty .object CompoundWrite.descriptorHooks
    u u.nodes.length (.object id) property fields | none
  guard (decide (value = .object id))
  return (id,w)

def Program.slot (p : Program) := Descriptor.data p.old p.nested p.nested true

def Program.remove (id : ObjectId) (h : World) (p : Program) : Option World := do
  let o ← h.node id
  guard (decide (o.own property = some p.slot))
  return h.setNode id (o.erase property)

def Program.actions (id : ObjectId) (p : Program) :=
  Objects.Assignment.Env.actions ctx id [.object id p.nested] (fun h _ => do
    return (.normal p.rhs,← p.remove id h))

def Program.erase (id : ObjectId) (h : World) (p : Program) : Option World := do
  let (.normal (some owner),t) ← Objects.Compound.Env.resolve ctx h [.object id p.nested] | none
  guard (decide (owner = .object id p.nested))
  let u ← p.remove id t
  let .none ← search u id property u.nodes.length | none
  return u

def Program.Erased (id : ObjectId) (h t : World) (p : Program) : Prop :=
  ∃ u o, Resolves ctx h [.object id p.nested] (.normal (some (.object id p.nested)),u) ∧
    u.node id = some o ∧ o.own property = some p.slot ∧
    t = u.setNode id (o.erase property) ∧ Search t id property t.nodes.length none

variable {p : Program} {id : ObjectId} {h t : World}

theorem remove_iff : p.remove id h = some t ↔
    ∃ o, h.node id = some o ∧ o.own property = some p.slot ∧
    t = h.setNode id (o.erase property) := by
  unfold Program.remove
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,slot,done⟩ := unpack ok
    cases done
    exact ⟨o,node,of_decide_eq_true (guarded slot),rfl⟩
  · rintro ⟨_,node,slot,rfl⟩
    exact repack node (repack (require_eq slot) rfl)

theorem erase_iff : p.erase id h = some t ↔ p.Erased id h t := by
  unfold Program.erase
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,got,more⟩ := unpack ok
    cases status <;> try cases more
    rename_i ref
    cases ref <;> try cases more
    obtain ⟨_,owner,more⟩ := unpack more
    rw [of_decide_eq_true (guarded owner)] at got
    obtain ⟨_,changed,more⟩ := unpack more
    obtain ⟨o,node,slot,rfl⟩ := remove_iff.mp changed
    obtain ⟨found,absent,done⟩ := unpack more
    cases found <;> cases done
    exact ⟨_,o,resolve_iff.mp got,node,slot,rfl,search_iff.mpr absent⟩
  · rintro ⟨_,_,got,node,slot,same,absent⟩
    exact repack (resolve_iff.mpr got) (repack (require_eq rfl)
      (repack (remove_iff.mpr ⟨_,node,slot,same⟩) (repack absent.run rfl)))

theorem Program.Erased.at_write (erased : p.Erased id h t) :
    Objects.Assignment.Executes (p.actions id) h
      (.throwValue (referenceError t).1,(referenceError t).2) := by
  obtain ⟨u,o,lhs,node,own,gone,absent⟩ := erased
  have remove : p.remove id u = some t := remove_iff.mpr ⟨_,node,own,gone⟩
  refine .normal (resolve_iff.mpr lhs) (.normal (repack remove rfl) (.thrown ?_))
  change Objects.Compound.Env.putBinding ctx t id p.rhs = _
  rw [Objects.Compound.Env.strict_deleted rfl absent]
  rfl
end JsProof.Test262.AssignmentDeleted
