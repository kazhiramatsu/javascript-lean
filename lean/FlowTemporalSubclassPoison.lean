import FlowTemporalSubclassPost

/-!
The poisoned descriptors are installed and callable. A counterfactual
ordinary read reaches the poison with the precise receiver. The observed
return uses the internal slot and reaches the allocated result instead.
These statements concern the helper's projected trial semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

theorem constructor_trap (good : Computed p (some x) y)
    (run : Step strict r p (some x) .poison w i t) (ops : Calls S) :
    ∃ j z, TemporalWorld.Trace (beginTrial r p .poison (some x)) w (.object j) z ∧
      Get ops z.heap j (key "constructor") (.object j) 2
        (ops (names w).fn (.object j) [] z.heap) ∧
      TemporalWorld.Trace (finish strict r p .poison (.object j)) z (y,i) t ∧
      t.heap.extra = z.heap.extra := by
  obtain ⟨_,z,entry,ret,_,same,_⟩ := unchanged good run
  have entered := (begin_iff good).mp (TemporalWorld.trace_iff.mp entry)
  obtain ⟨_,j,_,_,rfl,prepared,_⟩ := entered.resolve
  exact ⟨j,z,entry,constructorPoison prepared ops,ret,same⟩

theorem species_trap (good : Computed p (some x) y)
    (run : Step strict r p (some x) .poisonSpecies w i t) (ops : Calls S) :
    ∃ j z, TemporalWorld.Trace (beginTrial r p .poisonSpecies (some x)) w (.object j) z ∧
      Get ops z.heap (names w).box (.symbol (names w).sym) (.object (names w).box) 1
        (ops (names w).fn (.object (names w).box) [] z.heap) ∧
      TemporalWorld.Trace (finish strict r p .poisonSpecies (.object j)) z (y,i) t ∧
      t.heap.extra = z.heap.extra := by
  obtain ⟨_,z,entry,ret,_,same,_⟩ := unchanged good run
  have entered := (begin_iff good).mp (TemporalWorld.trace_iff.mp entry)
  obtain ⟨_,j,_,_,rfl,prepared,_⟩ := entered.resolve
  have box := (prepared.before.2 _ _ (scaffolded w r .poisonSpecies).2.2.2).1
  refine ⟨j,z,entry,?_,ret,same⟩
  have descriptor :
      (Trial.poisonSpecies.species (names w).id (names w).fn (names w).sym).own
        (.symbol (names w).sym) = some (.accessor (some (names w).fn) none true true) := by
    change (if Key.symbol (names w).sym = Key.symbol (names w).sym then some _ else none) = _
    exact ite_eq_left rfl
  exact ⟨_,.own box descriptor,.getter⟩

end JsProof.Test262.TemporalSubclassComposition
