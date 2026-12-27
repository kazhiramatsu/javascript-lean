import Test262ClassDescriptorEvaluate

/-!
Object.getOwnPropertyDescriptor allocates an ordinary object with its
own fields. verifyProperty with just enumerable and configurable checks
a second copy, then probes deletion without restoring the property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


abbrev proto := ObjectBox.Brand.ordinary.prototype

def snapshot (h : World) (id : ObjectId) (k : Key) : Option (ObjectId × World) := do
  let (.object fn,t) ← normal (IntrinsicOwn.getOwnDescriptor h id proto k) | none
  return (fn,t)

def Snapshot (h : World) (id : ObjectId) (k : Key) (j : ObjectId) (t : World) :=
  ∃ o d, h.node id = some o ∧ o.own k = some d ∧
    IntrinsicOwn.getOwnDescriptor h id proto k = some (.normal (.object j),t) ∧
    IntrinsicOwn.Fresh h t proto j d

variable {h t : World} {id j : ObjectId} {k : Key} {o : Object} {d : Descriptor}

theorem snapshot_iff : snapshot h id k = some (j,t) ↔ Snapshot h id k j t := by
  constructor
  · intro ok
    obtain ⟨⟨v,_⟩,read,done⟩ := unpack ok
    cases v <;> cases done
    have seen := normal_iff.mp read
    cases found : h.node id with
    | none => rw [IntrinsicOwn.getOwnDescriptor,found] at seen; cases seen
    | some old =>
      cases hit : old.own k with
      | none => rw [IntrinsicOwn.missing found hit] at seen; cases seen
      | some d =>
        obtain ⟨_,_,called,copy⟩ := IntrinsicOwn.returned found hit proto
        rw [called] at seen
        cases seen
        exact ⟨_,_,found,hit,called,copy⟩
  · rintro ⟨_,_,_,_,called,_⟩
    exact repack (normal_iff.mpr called) rfl

theorem hidden (node : h.node id = some o) (own : o.own k = some d)
    (hide : d.enumerable = false) : ¬ Properties.Enumerates h id k := by
  intro path
  cases path with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    rw [hide] at visible
    cases visible
  | parent found missing =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at missing
    cases missing

def verify (h : World) (id : ObjectId) (k : Key) : Option World := do
  let (_,t) ← snapshot h id k
  let node ← t.node id
  let d ← node.own k
  guard (decide (d.enumerable = false))
  guard (decide (d.configurable = true))
  let (true,u) ← normal (Properties.delete t id k) | none
  return u

structure Verified (h : World) (id : ObjectId) (k : Key) (u : World) : Prop where
  probe : ∃ j t o d, Snapshot h id k j t ∧ h.node id = some o ∧ t.node id = some o ∧
    o.own k = some d ∧ d.enumerable = false ∧ (¬ Properties.Enumerates t id k) ∧
    d.configurable = true ∧ Properties.delete t id k = some (.normal true,u) ∧
    u.node id = some (o.erase k) ∧ (o.erase k).own k = none

theorem verify_iff : verify h id k = some t ↔ Verified h id k t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
    have snap := snapshot_iff.mp read
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,own,ok⟩ := unpack ok
    obtain ⟨_,enum,ok⟩ := unpack ok
    obtain ⟨_,config,ok⟩ := unpack ok
    obtain ⟨⟨del,_⟩,ran,ok⟩ := unpack ok
    cases del <;> cases ok
    obtain ⟨_,_,old,_,_,copy⟩ := snap
    cases Option.some.inj ((copy.preserves old).symm.trans node)
    have hide := of_decide_eq_true (guarded enum)
    have removable := of_decide_eq_true (guarded config)
    obtain ⟨deletion,found,missing⟩ := Properties.delete_present node own removable
    have same := normal_iff.mp ran
    rw [deletion] at same
    cases same
    exact ⟨_,_,_,_,snapshot_iff.mp read,old,node,own,hide,hidden node own hide,removable,
      deletion,found,missing⟩
  · rintro ⟨_,_,_,_,snap,_,node,own,hide,_,config,ran,_,_⟩
    exact repack (snapshot_iff.mpr snap) (repack node (repack own
      (repack (x := ()) (by rw [hide];rfl) (repack (x := ()) (by rw [config];rfl)
        (repack (normal_iff.mpr ran) rfl)))))
end JsProof.Test262.ClassDescriptor
