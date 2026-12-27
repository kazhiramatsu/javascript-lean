import Test262IntrinsicOwn

/-!
Construct the local heap premises for every admitted slot, including a global
holder. This witness checks consistency of the local layout. It does not create
a complete JavaScript realm or prescribe identities for a host's other built-ins.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Program.holder (p : Program) : ObjectId := if p.site.owner = ["this"] then 0 else 1

def Program.layout (p : Program) (d : Descriptor) : Object :=
  { prototype := some 2,properties := [(p.site.key,d)] }

theorem Program.layout_slot (p : Program) (d : Descriptor) :
    (p.layout d).own p.site.key = some d := by
  have same := Object.own_put ({prototype := some 2} : Object) p.site.key d
  exact same

variable {p : Program} {d : Descriptor}

theorem declared_object (p : Program) (d : Descriptor) (sep : p.separate = true) :
    ∃ root : Object, root.own p.site.key = some d ∧ root.own p.localKey = some (slot .undef) ∧
      ∀ a, p.aliasKey = some a → root.own a = some (slot .undef) := by
  have neq : p.site.key ≠ p.localKey := of_decide_eq_true (Bool.and_eq_true_iff.mp sep).1
  let before := (p.layout d).put p.localKey (slot .undef)
  have source : before.own p.site.key = some d :=
    ((p.layout d).own_put_other neq _).trans (p.layout_slot d)
  have uninit : before.own p.localKey = some (slot .undef) :=
    Object.own_put _ _ _
  cases h : p.aliasKey with
  | none =>
    refine ⟨before,source,uninit,?_⟩
    intro a eq; cases eq
  | some a =>
    rw [Program.separate,h] at sep
    have distinct := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sep).2
    refine ⟨before.put a (slot .undef),
      (before.own_put_other (of_decide_eq_true distinct.2) _).trans source,
      (before.own_put_other (Ne.symm (of_decide_eq_true distinct.1)) _).trans uninit,?_⟩
    intro b eq
    cases eq
    exact Object.own_put _ _ _

theorem inhabited (sep : p.separate = true) (d : Descriptor) :
    ∃ h : Heap Unit, Declared p h 0 ∧ HasSlot h p.holder p.site.key d := by
  obtain ⟨root,source,uninit,alias⟩ := declared_object p d sep
  let h : Heap Unit := ⟨[root,p.layout d,{}],()⟩
  refine ⟨h,⟨⟨root,rfl,uninit⟩,fun a eq => ⟨root,rfl,alias a eq⟩⟩,?_⟩
  rw [Program.holder]
  split
  · exact ⟨root,rfl,source⟩
  · exact ⟨p.layout d,rfl,p.layout_slot d⟩

theorem Program.Success.realized (ok : p.Success) :
    ∃ (o : Origin) (h : Heap Unit), p.origin = some o ∧ Declared p (h : Heap Unit) 0 ∧
      HasSlot h p.holder p.site.key o.shape.sample ∧
      Executed p (fun _ => True) h 0 p.holder 2 o.shape.sample := by
  obtain ⟨_,sep,o,origin,runs⟩ := ok
  obtain ⟨h,declared,own⟩ := inhabited sep o.shape.sample
  exact ⟨o,h,origin,declared,own,
    runs Unit (fun _ => True) h 0 p.holder 2 o.shape.sample declared own
      o.shape.sample_matches (fun _ _ _ _ _ => True.intro)⟩
end JsProof.Test262.IntrinsicOwn
