import Test262TemporalBuiltinPath

/-!
Ordinary lookup of @@toStringTag on a function passes first through
Function.prototype, then Object.prototype. Temporal objects instead
supply their own tag. All four observations use the very same heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalBuiltin
open Objects
open GeneratorMeta (V str key ascii flag)
open IntrinsicOwn (HasSlot Reads)

structure Parents where
  base : ObjectId
  function : ObjectId

def Parents.pick (ids : Parents) (callable : Bool) : ObjectId :=
  if callable then ids.function else ids.base

variable {S : Type} {h : Heap S} {i root : ObjectId} {s : Target} {ids : Parents}

def Ends (h : Heap S) (ids : Parents) : Prop :=
  ∃ base fn,
    h.node ids.base = some base ∧ base.prototype = none ∧
    base.own Tagging.tagKey = none ∧ base.own (key "prototype") = none ∧
    h.node ids.function = some fn ∧ fn.prototype = some ids.base ∧
    fn.own Tagging.tagKey = none

def Target.tagSlot (s : Target) : Option Descriptor :=
  if s.callable then none else some (.data s.tag false false true)

def Target.prototypeSlot (h : Heap S) (calls : IntrinsicType.Callability) (o : Object) :
    Target → Prop
  | .ctor _ => ∃ j obj, o.own (key "prototype") = some (.data (.object j) false false false) ∧
      h.node j = some obj ∧ calls j = false
  | _ => o.own (key "prototype") = none

structure Live (h : Heap S) (calls : IntrinsicType.Callability) (ids : Parents)
    (root i : ObjectId) (s : Target) : Prop where
  paths : Paths h root i s
  chain : Ends h ids
  distinct : ids.base ≠ ids.function
  callable : calls i = s.callable
  subject : ∃ o, h.node i = some o ∧ o.extensible = true ∧
    o.prototype = some (ids.pick s.callable) ∧ o.own Tagging.tagKey = s.tagSlot ∧
    s.prototypeSlot h calls o

def operations (r : Boxing.Realm S) (call : Calls S) (calls : IntrinsicType.Callability) :
    Tagging.Operations S where
  realm := r
  brands := ⟨fun _ _ => false, fun _ _ => .ordinary⟩
  slots := fun _ j => { callable := calls j }
  get := fun t j k receiver => Objects.get call t j k receiver 3

variable {calls : IntrinsicType.Callability}

theorem tag_read (ok : Live h calls ids root i s) (call : Calls S) :
    Get call h i Tagging.tagKey (.object i) 3 (.normal s.tag,h) := by
  obtain ⟨o,node,_,parent,own,_⟩ := ok.subject
  unfold Target.tagSlot at own
  cases b : s.callable with
  | false =>
    rw [b] at own
    exact ⟨_,Search.own node own,Objects.Read.data⟩
  | true =>
    rw [b] at own parent
    obtain ⟨base,fn,obj,stop,missing,_,found,next,absent⟩ := ok.chain
    have eq : s.tag = .undef := by cases s <;> first | rfl | cases b
    rw [eq]
    exact ⟨none,Search.parent node own parent
      (Search.parent found absent next (Search.missing obj missing stop)),Objects.Read.absent⟩

theorem rendered (ok : Live h calls ids root i s) (r : Boxing.Realm S) (call : Calls S) :
    Tagging.Describes (operations r call calls) h (.object i) (.normal s.display,h) := by
  obtain ⟨o,node,_⟩ := ok.subject
  have coerce : Lineage.coerce (operations r call calls).realm h (.object i) =
      some (.normal i,h) := rfl
  have ordinary : Arrays.Classifies (operations r call calls).brands h (.object i)
      (.normal false) := .ordinary node rfl rfl
  have hit : (operations r call calls).get h i Tagging.tagKey (.object i) =
      some (.normal s.tag,h) := get_iff.mp (tag_read ok call)
  have trace := Tagging.Describes.read coerce ordinary hit
  have slots : (operations r call calls).slots h i = s.slots := by
    change Tagging.Slots.mk false (calls i) false false false false false false = _
    rw [ok.callable]
    rfl
  rw [slots] at trace
  exact trace

theorem display_run (ok : Live h calls ids root i s) (r : Boxing.Realm S) (call : Calls S) :
    Tagging.run (operations r call calls) h (.object i) = some (.normal s.display,h) := by
  apply Tagging.complete _ (rendered ok r call)
  intro j t _ v o u handler _ _ proxy
  cases proxy

def Last (h : Heap S) (calls : IntrinsicType.Callability) (i : ObjectId) : Query → Prop
  | .read => ∀ call, Get call h i (key "prototype") (.object i) 2 (.normal .undef,h)
  | .typeOf name => ∃ v, Reads h i (key "prototype") v ∧
      IntrinsicType.typeOf calls v = .primitive (.text name)
  | .own b => ∃ o, h.node i = some o ∧ (o.own (key "prototype")).isSome = b

theorem last {q : Query} (ok : Live h calls ids root i s) (accept : approved s q = true) :
    Last h calls i q := by
  obtain ⟨o,node,_,parent,_,prop⟩ := ok.subject
  cases s <;> cases q <;> try cases accept
  · obtain ⟨base,_,obj,stop,_,missing,_⟩ := ok.chain
    exact fun _ => ⟨none,Search.parent node prop parent
      (Search.missing obj missing stop),Objects.Read.absent⟩
  · obtain ⟨j,_,own,_,nc⟩ := prop
    refine ⟨_,IntrinsicOwn.reads node own,?_⟩
    rw [approved,decide_eq_true_eq] at accept
    rw [accept,IntrinsicType.typeOf,nc]
    rfl
  all_goals
    refine ⟨o,node,?_⟩
    change o.own (key "prototype") = none at prop
    rw [approved,Bool.not_eq_true'] at accept
    rw [prop,accept]
    rfl

end JsProof.Test262.TemporalBuiltin
