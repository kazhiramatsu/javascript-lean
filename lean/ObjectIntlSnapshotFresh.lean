import ObjectIntlSnapshotOptions
import ObjectIntlConstruction

/-!
Two resolvedOptions calls on one branded receiver preserve the
previous record and allocate distinct ordinary objects. Locale and
numbering-system results stay parameters in the identity proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Snapshot
open Values (Text)
open Options.Record (result parent_result)
variable {S : Type}

structure Payload where
  locale : Text
  numbers : Text

def output (f : Family) (custom : Bool) (d : Payload) :=
  result d.locale (f.output custom d.numbers)

def keys : Family → List String
  | .list => ["locale","type","style"]
  | .relative => ["locale","style","numeric","numberingSystem"]
  | .segmenter => ["locale","granularity"]

theorem order (f : Family) (c : Bool) (d : Payload) :
    (output f c d).properties.map Prod.fst = (keys f).map Options.field := by
  cases f <;> cases c <;> rfl

def invoke (f : Family) (custom : Bool) (d : Payload) (brands : Slots)
    (self : Value) (h : Heap S) :=
  enter brands f.service.name self [] h fun _ _ current =>
    let (j,next) := current.allocate (output f custom d)
    some (.normal j,next)

def afterwards (f : Family) (custom : Bool) (d : Payload) (h : Heap S) :=
  (h.allocate (output f custom d)).2

structure Returned (f : Family) (custom : Bool) (d : Payload) (brands : Slots)
    (id : ObjectId) (h : Heap S) : Prop where
  call : invoke f custom d brands (.object id) h =
    some (.normal h.nodes.length,afterwards f custom d h)
  fresh : h.node h.nodes.length = none
  result : (afterwards f custom d h).node h.nodes.length = some (output f custom d)
  parent : (output f custom d).prototype = some 0
  order : (output f custom d).properties.map Prod.fst = (keys f).map Options.field
  previous : ∀ i o, h.node i = some o → (afterwards f custom d h).node i = some o

theorem returned (f : Family) (c : Bool) (d : Payload) {brands : Slots} {id}
    (valid : brands id f.service.name = true) (h : Heap S) : Returned f c d brands id h := by
  refine ⟨?_,h.allocate_fresh (output f c d),h.node_allocate _,parent_result _ _,order _ _ _,
    fun _ _ found => Heap.allocate_preserves found _⟩
  rw [invoke,accepts valid]
  rfl

structure FreshPair (f : Family) (d : Payload) (brands : Slots) (id : ObjectId)
    (h : Heap S) : Prop where
  first : Returned f false d brands id h
  second : Returned f false d brands id (afterwards f false d h)
  retained : (afterwards f false d (afterwards f false d h)).node h.nodes.length =
    some (output f false d)
  distinct : h.nodes.length ≠ (afterwards f false d h).nodes.length

theorem freshPair (f : Family) (d : Payload) {brands : Slots} {id}
    (valid : brands id f.service.name = true) (h : Heap S) : FreshPair f d brands id h := by
  have a := returned f false d valid h
  have b := returned f false d valid (afterwards f false d h)
  refine ⟨a,b,b.previous _ _ a.result,?_⟩
  intro same
  have rested := b.fresh
  rw [← same,a.result] at rested
  cases rested

end JsProof.Objects.Intl.Snapshot
