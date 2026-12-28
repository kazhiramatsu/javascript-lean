import Test262DescriptorViewRealm

/-! Construction, ordinary inheritance and ToPropertyDescriptor all
use the same identities. A projected getter observes the fresh source
as receiver, including when the lookup traverses several ancestors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorView
open Objects
open DescriptorScripts (Store State hooks construct ordinary localFunction prototypeKey)
open Objects.Properties (Fetch Fields Field consume)

def prototypeOf (f : Family) : Object := {prototype := some f.proto}

structure Ready (h : Store) (f : Family) : Prop where
  bound : localFunction h f.owner = some (f.ctor,.empty)
  object : h.node f.ctor = some f.constructor
  parent : ordinary h f.proto = true

theorem ready (f : Family) : Ready realm f := by
  cases f <;> exact ⟨rfl,rfl,rfl⟩

theorem create (r : Ready h f) :
    construct h f.owner = some
      (.normal (.object h.nodes.length),(h.allocate (prototypeOf f)).2) := by
  rw [construct,r.bound]
  dsimp only [bind,Option.bind]
  rw [r.object]
  have own : f.constructor.own prototypeKey =
      some (.data (.object f.proto) false false false) := rfl
  dsimp only [bind,Option.bind]
  rw [own]
  dsimp only [bind,Option.bind]
  rw [r.parent]
  rfl

theorem new_receiver (r : Ready h f) :
    ∃ i t, construct h f.owner = some (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some (prototypeOf f) ∧
      ∀ j o, h.node j = some o → t.node j = some o :=
  ⟨_,_,create r,h.allocate_fresh (prototypeOf f),h.node_allocate (prototypeOf f),
    fun _ _ old => Heap.allocate_preserves old (prototypeOf f)⟩

theorem inherited {h : Store} {attr : Field}
    (fresh : h.node i = some (prototypeOf f)) (parent : Search h f.proto attr.key n hit) :
    Search h i attr.key (n+1) hit :=
  .parent fresh rfl rfl parent

theorem data {h : Store} {attr : Field} (fresh : h.node i = some (prototypeOf f))
    (parent : Search h f.proto attr.key n (some ⟨j,.data v w e c⟩)) (d : Fields) :
    Fetch hooks i (n+1) h d attr (consume hooks d attr (.normal v,h)) :=
  .read (inherited fresh parent) .data

theorem accessor {h : Store} {attr : Field} (fresh : h.node i = some (prototypeOf f))
    (parent : Search h f.proto attr.key n (some ⟨j,.accessor (some g) s e c⟩))
    (d : Fields) :
    Fetch hooks i (n+1) h d attr (consume hooks d attr (hooks.call g (.object i) [] h)) :=
  .read (inherited fresh parent) .getter

theorem concretize {B : Type} {full : Objects.Properties.Hooks B}
    {R : Objects.Properties.View.Rel State B} {h u : Store} {t : Heap B}
    (sim : Objects.Properties.View.Preserves hooks full R) (ok : R h t)
    (checked : Objects.Properties.toDescriptor hooks h n src = some (c,u)) :
    ∃ v, Objects.Properties.toDescriptor full t n src = some (c,v) ∧ R u v :=
  Objects.Properties.View.to_descriptor sim ok checked

end JsProof.Test262.DescriptorView
