import JModelIteratorConcatInspect

/-!
The reference prototype is derived by creating a values iterator, constructing a map helper with an identity callback, then reading the helper’s own prototype. The two concat checks share that comparison heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatMetadata
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session concatId installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatMeta (entry initial inspected tagOps linked)
open IteratorInner.ValuesPath (beginAt actions)
open IteratorTrace (Cell valuesFn)
open IteratorFrom (ObjectResult func)
open IteratorInner (mapActions extend)
open GeneratorMeta (ascii key Probe)
open IteratorPlan (iterCtor)
open IteratorShape (functionProto)
open ConcatClient (begin begin_eq)

def mapHelper : Code Memory ObjectId :=
  (emit (fun h : Memory => h.allocate IteratorStream.fresh)).bind fun i =>
    .read fun h => insist (decide (staticRead h i (key "values") = some (.object valuesFn))) <|
    (.action (fun u => beginAt u i) "array iterator is missing" : Code Memory (Objects.Completion V)).bind fun
      | .normal (.object cursor) =>
        (emit fun t : Memory => t.allocate func).bind fun arrow =>
          let a := extend (mapActions arrow (fun u v _ => some (.normal v,u))) actions
          (.action (fun u => IteratorCounter.prepare a .map u cursor arrow)
            "map callback was rejected" : Code Memory Iteration.Record).bind fun r =>
              .read fun v =>
                let (j,w) := v.allocate {prototype := some helperProto}
                .write (IteratorTrace.setFrame w j ⟨r,⟨.map arrow,0⟩,.suspendedStart⟩) (.done j)
      | _ => .blocked "values did not yield an iterator"

theorem map_eq : effect mapHelper initial = IteratorConcatMeta.mapHelper := by
  have applied {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl
  rw [mapHelper,sequence,emit_effect,IteratorConcatMeta.mapHelper]
  rw [applied]
  dsimp only
  rw [effect,Flow.Linear.test]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,Flow.Linear.action]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    cases v with
    | object cursor =>
      dsimp only
      rw [sequence,emit_effect]
      rw [applied]
      rw [sequence,Flow.Linear.action]
      apply continue_eq
      rintro ⟨r,u⟩
      rfl
    | _ => rfl
  | _ => rfl

def mapPrototype : Code Memory ObjectId :=
  mapHelper.bind fun i => .read fun h => fetch (IteratorProps.parentOf h i) .done

theorem prototype_read : effect mapPrototype initial = IteratorConcatMeta.mapPrototype := by
  rw [mapPrototype,sequence,map_eq,IteratorConcatMeta.mapPrototype]
  apply continue_eq
  rintro ⟨i,h⟩
  rw [effect,Flow.Linear.lookup]
  rfl

def helpers (x : Values.Datum) (r : ObjectResult) (y : Values.Datum) : Code Memory Unit :=
  mapPrototype.bind fun p =>
    (begin actions []).bind fun s =>
      (inspect p s x).bind fun _ => .read fun t =>
        let (a,i,v) := IteratorConcatMeta.source t r
        .write v <| (begin a [i]).bind fun q => inspect p q y

theorem helpers_eq (x : Values.Datum) (r : ObjectResult) (y : Values.Datum) :
    store (helpers x r y) initial = IteratorConcatMeta.helpers x r y := by
  rw [helpers,store_bind,prototype_read,IteratorConcatMeta.helpers]
  apply continue_eq
  rintro ⟨p,h⟩
  rw [store_bind,begin_eq]
  apply continue_eq
  rintro ⟨s,u⟩
  rw [store_then,inspect_eq]
  apply continue_eq
  intro t
  rw [store_read,store_write,store_bind,begin_eq]
  apply continue_eq
  rintro ⟨q,w⟩
  exact inspect_eq p q y w

end JsProof.JSCert.Registered.ConcatMetadata
