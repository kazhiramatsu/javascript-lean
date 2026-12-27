import Test262ClassFieldKeysHelper

/-!
The instance check reads the current heap after every prior destructive
probe. A successful check proves absence of both other properties and
a complete probe on the instance, including disappearance of the key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.ClassDefinition (Field Pending Captured Filled)
open ClassProcess (Site Runner)
open Classes.Fields (Scalar)

def Probe.run (site : Site) (h : World) (p : Probe) : Option World := do
  missing h site.cls.prototype p.onPrototype
  missing h site.cls.ctor p.onClass
  let k ← p.onInstance.resolve h
  let d ← p.value.datum
  let old := Objects.Value.primitive d
  let sample ← Classes.Fields.trial (some p.value) old
  let o ← h.node site.obj
  guard (decide (o.own k = some (.fresh old)))
  return CopyScripts.probe h site.obj o k old sample

def Verified (s : Site) (h : World) (p : Probe) (t : World) : Prop :=
  Absent h s.cls.prototype p.onPrototype ∧ Absent h s.cls.ctor p.onClass ∧
  ∃ k d sample o,
    p.onInstance.resolve h = some k ∧ p.value.datum = some d ∧
    Classes.Fields.trial (some p.value) (.primitive d) = some sample ∧
    Objects.Value.primitive d ≠ sample ∧
    h.node s.obj = some o ∧ o.own k = some (.fresh (.primitive d)) ∧
    t = CopyScripts.probe h s.obj o k (.primitive d) sample ∧
    ∀ call, Tested call h s.obj k (.primitive d) sample t

variable {s : Site} {h t : World} {p : Probe} {ps : List Probe}

theorem probe_iff : p.run s h = some t ↔ Verified s h p t := by
  constructor
  · intro ok
    obtain ⟨_,proto,ok⟩ := unpack ok
    obtain ⟨_,ctor,ok⟩ := unpack ok
    obtain ⟨_,k,ok⟩ := unpack ok
    obtain ⟨_,d,ok⟩ := unpack ok
    obtain ⟨_,trial,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,found,done⟩ := unpack ok
    cases done
    have hit := of_decide_eq_true (guarded found)
    exact ⟨missing_iff.mp proto,missing_iff.mp ctor,_,_,_,_,k,d,trial,
      Classes.Fields.trial_different trial,node,hit,rfl,fun call => tested call node hit⟩
  · rintro ⟨proto,ctor,_,_,_,_,k,d,trial,_,node,found,rfl,_⟩
    refine repack (missing_iff.mpr proto) (repack (missing_iff.mpr ctor)
      (repack k (repack d (repack trial (repack node (repack (x := ()) ?_ rfl))))))
    rw [decide_eq_true found]
    rfl

theorem Verified.removed (ok : Verified s h p t) :
    t.extra = h.extra ∧ ∃ k o, p.onInstance.resolve h = some k ∧
      t.node s.obj = some o ∧ o.own k = none := by
  obtain ⟨_,_,k,_,_,o,label,_,_,_,node,_,rfl,_⟩ := ok
  exact ⟨rfl,k,_,label,Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _,
    Object.own_erase _ _⟩

def checks (s : Site) (h : World) : List Probe → Option World
  | [] => some h
  | x::xs => do checks s (← x.run s h) xs

inductive Checked (s : Site) : World → List Probe → World → Prop where
  | nil {h : World} : Checked s h [] h
  | cons {h u t : World} {p : Probe} {ps : List Probe} :
      Verified s h p u → Checked s u ps t → Checked s h (p::ps) t

theorem checks_iff : checks s h ps = some t ↔ Checked s h ps t := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok; exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .cons (probe_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ rest => exact repack (probe_iff.mpr first) rest

theorem Checked.locals (ok : Checked s h ps t) : t.extra = h.extra := by
  induction ok with
  | nil => rfl
  | cons first _ rest => exact rest.trans first.removed.1
end JsProof.Test262.ClassFieldKeys
