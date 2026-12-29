import Test262TemporalAliasCheck
import Test262TemporalTypesArray

/-!
Allocate the field bag before the containing array. The callback reads
a string at index zero and the very same bag at index one, even after
the first conversion allocated its result. Each visitation observes the
brand and value in the newly created Temporal instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

abbrev Snapshot := Alias.State
abbrev Realm := TemporalInvalid.Realm

variable {S : Type} {r : Realm} {a : Pair} {x : Cell} {f : Family}
  {w u t : Snapshot S}

def added (w : Snapshot S) (next : World S) : Snapshot S :=
  ⟨next,fun i => if i = w.world.heap.nodes.length then none else w.ids i⟩

theorem addedKeeps {v : World S} (ex : w.world.extendsHeap v) : Extend w (added w v) := by
  refine ⟨ex,?_⟩
  intro i o h
  exact ite_eq_right (Nat.ne_of_lt (Heap.node_lt h))

def items (a : Pair) (b : ObjectId) : List Objects.Value :=
  [.primitive (.text a.string),.object b]

structure Ready (r : Realm) (a : Pair) (w : Snapshot S) (b i : ObjectId)
    (t : Snapshot S) : Prop where
  setup : ∃ v, TemporalMerge.Prepared r w.world a.bag.properties b v ∧
    TemporalTypes.Literal r v (items a b) i t.world
  length : IntrinsicOwn.Reads t.world.heap i Assign.lengthKey (.primitive (.number (.ofNat 2)))
  first : IntrinsicOwn.Reads t.world.heap i (Assign.indexKey 0) (.primitive (.text a.string))
  later : ∀ z, Extend t z →
    IntrinsicOwn.Reads z.world.heap i (Assign.indexKey 1) (.object b) ∧
    ∀ k, TemporalTypes.Seen z.world b k (a.bag.properties k)
  keeps : Extend w t

theorem ready (a : Pair) (clean : TemporalTypes.Clean r w.world) :
    ∃ b i t, Ready r a w b i t := by
  obtain ⟨b,v,openBag⟩ := TemporalMerge.prepare clean a.bag.properties
  have small : (items a b).length ≤ Arrays.maxLength := by change 2 ≤ Arrays.maxLength; decide
  obtain ⟨i,s,made,read,ev⟩ := TemporalTypes.literal r v small
  let t := added (added w v) s
  have ex : Extend w t := (addedKeeps openBag.kept).trans (addedKeeps ev)
  have base := read.2 s s.unchanged
  refine ⟨b,i,t,⟨_,openBag,made⟩,base.1,base.2 0 _ rfl,?_,ex⟩
  intro z e
  have kept := World.append ev e.1
  refine ⟨(read.2 z.world e.1).2 1 _ rfl,?_⟩
  intro k
  rw [← TemporalMerge.lookup a.bag.properties k]
  exact (openBag.stored.preserved kept).read (clean.preserved (ex.trans e).1) k

structure Visit (r : Realm) (a : Pair) (x : Cell) (w t : Snapshot S) : Prop where
  run : ∃ b i s j u k, Ready r a w b i s ∧ Created r.prototype s x j u ∧
    Created r.prototype u x k t ∧ j ≠ k ∧ Holds r.prototype t j x ∧
    IntrinsicOwn.Reads u.world.heap i (Assign.indexKey 1) (.object b) ∧
    (∀ p, TemporalTypes.Seen u.world b p (a.bag.properties p))
  keeps : Extend w t

theorem visit (clean : TemporalTypes.Clean r w.world) (h : Shared a f x) :
    ∃ t, Visit r a x w t := by
  obtain ⟨b,i,s,init⟩ := ready a clean
  obtain ⟨j,u,first⟩ := Alias.create r.prototype s h.bag.valid
  obtain ⟨k,t,second⟩ := Alias.create r.prototype u h.bag.valid
  have different : j ≠ k := by
    intro eq
    have fresh := second.iso.2.1
    rw [← eq,first.node] at fresh
    contradiction
  exact ⟨_,⟨b,i,s,j,u,k,init,first,second,different,first.toHolds.keep second.keeps,
    init.later u first.keeps⟩,init.keeps.trans (first.keeps.trans second.keeps)⟩

end JsProof.Test262.TemporalAlias
