import Test262RegExpResultProbeAccess

/-! Object.defineProperty converts a freshly allocated descriptor
literal before updating an initially absent ordinary string property.
Array index and length definitions are outside this installation rule. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpMatch (resolve Resolved resolved)
open Objects.Properties (Hooks Fields toDescriptor applyOne defineProperty Applies)

def hooks (h : World) : Hooks State :=
  ⟨getter,fun _ f => f == setter h⟩

def fields (h : World) : Fields := {setter := some (some (setter h))}

def convert (h : World) : Option World := do
  let (.normal d,u) ← toDescriptor (hooks h) (reserve h) 3 (.object h.nodes.length) | none
  guard (decide (d = fields h))
  return u

theorem converted (ok : convert h = some u) :
    toDescriptor (hooks h) (reserve h) 3 (.object h.nodes.length) =
      some (.normal (fields h),u) := by
  obtain ⟨⟨c,t⟩,read,last⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | normal d =>
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp last
    cases done
    have same := of_decide_eq_true (GeneratorMeta.guarded hit)
    subst d
    exact read
  | typeError | throwValue => cases last

def installedSlot (id : ObjectId) := Descriptor.accessor none (some id) false false

def install (site : Site) (k : Key) (h : World) : Option World := do
  guard (k.arrayIndex.isNone && decide (k ≠ Assign.lengthKey))
  guard (resolve h site.path)
  let u ← convert h
  let before ← u.node site.owner
  guard (before.own k).isNone
  let (.normal (.object i),t) ← applyOne .object u site.owner k (fields h) | none
  guard (decide (i = site.owner))
  let after ← t.node site.owner
  guard (decide (after.own k = some (installedSlot (setter h))))
  return t

structure Installed (site : Site) (k : Key) (h t : World) : Prop where
  ordinary : k.arrayIndex.isNone = true ∧ k ≠ Assign.lengthKey
  method : Resolved h site.path
  converted : ∃ u o, toDescriptor (hooks h) (reserve h) 3 (.object h.nodes.length) =
    some (.normal (fields h),u) ∧ u.node site.owner = some o ∧ o.own k = none ∧
    Applies .object u site.owner k (fields h) (.normal (.object site.owner),t)
  definition : defineProperty .object (hooks h) (reserve h) 3 (.object site.owner) k
    (.object h.nodes.length) = some (.normal (.object site.owner),t)
  resulting : ∃ o, t.node site.owner = some o ∧ o.own k = some (installedSlot (setter h))

theorem installed (ok : install site k h = some t) : Installed site k h t := by
  obtain ⟨_,ordinary,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨u,conv,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨o,found,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,free,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨c,w⟩,apply,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨slot,notLength⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded ordinary)
  have fresh : o.own k = none := by
    have test := GeneratorMeta.guarded free
    cases eq : o.own k with
    | none => rfl
    | some => rw [eq] at test;cases test
  cases c with
  | typeError | throwValue => cases more
  | normal v =>
    cases v with
    | primitive | symbol => cases more
    | object i =>
      obtain ⟨_,owner,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨updated,node,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp more
      cases last
      have eq := of_decide_eq_true (GeneratorMeta.guarded owner)
      subst i
      have step := converted conv
      refine ⟨⟨slot,of_decide_eq_true notLength⟩,resolved (GeneratorMeta.guarded method),
        ⟨u,o,step,found,fresh,Objects.Properties.applyOne_iff.mp apply⟩,?_,
        ⟨updated,node,of_decide_eq_true (GeneratorMeta.guarded hit)⟩⟩
      rw [Objects.Properties.after_conversion step]
      exact apply

end JsProof.Test262.RegExpResultProbe
