import Test262ObjectLineageCreated

/-!
A default subclass forwards with its actual NewTarget. Even an object
argument cannot replace the distinct allocation. Ordinary constructor
bodies still run with the selected receiver and preserve recorded writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
variable {h t : World} {i j p : ObjectId} {v : V} {result : CompletionOf}

theorem selected (readBack : read h i (key "prototype") = some (.object p))
    (ordinary : p ≠ globalId) :
    prototypeFor h i Brand.ordinary.prototype = some p := by
  rw [prototypeFor,readBack]
  change ((do
    guard (p != globalId)
    return p) : Option ObjectId) = _
  have differ : (p != globalId) = true := by
    change (!decide (p = globalId)) = true
    rw [decide_eq_false ordinary]; rfl
  rw [differ]
  rfl

theorem new_target (args : List V) (other : i ≠ Brand.ordinary.ctor)
    (source : prototypeFor h i Brand.ordinary.prototype = some p) :
    objectConstruction h i args =
        some (.normal (.object h.nodes.length),(Boxing.allocated h p).heap) ∧
      Boxing.New h (Boxing.blank p) h.nodes.length (Boxing.allocated h p).heap ∧
      Lineage.reflectGet (Boxing.allocated h p).heap (.object h.nodes.length) =
        some (.normal (.object p),(Boxing.allocated h p).heap) := by
  have made := (Boxing.allocated_new h p).1
  refine ⟨?_,made,Lineage.direct_iff.mpr ⟨_,made.shape,rfl⟩⟩
  have different : (i == Brand.ordinary.ctor) = false := decide_eq_false other
  rw [objectConstruction,different,source]
  rfl

theorem forwards (args : List V) (other : i ≠ Brand.ordinary.ctor)
    (allowed : constructible h (.object i) = true)
    (usable : rejectsConstruction (.object i) = false)
    (kind : function h i = some .subclass) {o}
    (node : h.node i = some o) (parent : o.prototype = some Brand.ordinary.ctor) :
    construct h (.object i) none args = objectConstruction h i args ∧
    construct h (.object Brand.ordinary.ctor) (some (.object i)) args =
      objectConstruction h i args := by
  have different : (i == Brand.ordinary.ctor) = false := decide_eq_false other
  constructor
  · rw [construct]
    dsimp only [Option.getD]
    rw [allowed,usable]
    change (if i == Brand.ordinary.ctor then objectConstruction h i args else _) = _
    rw [different,kind,node]
    change ((do
      guard (o.prototype == some Brand.ordinary.ctor)
      objectConstruction h i args) : ResultOf) = _
    rw [parent]
    rfl
  · rw [construct]
    dsimp only [Option.getD]
    rw [allowed]
    rfl

theorem subclass_fresh (args : List V) (other : i ≠ Brand.ordinary.ctor)
    (allowed : constructible h (.object i) = true)
    (usable : rejectsConstruction (.object i) = false)
    (kind : function h i = some .subclass) {o}
    (node : h.node i = some o) (parent : o.prototype = some Brand.ordinary.ctor)
    (readBack : read h i (key "prototype") = some (.object p))
    (valid : p ≠ globalId) :
    ∃ id after, construct h (.object i) none args = some (.normal (.object id),after) ∧
      construct h (.object Brand.ordinary.ctor) (some (.object i)) args =
        some (.normal (.object id),after) ∧
      Boxing.New h (Boxing.blank p) id after ∧
      Lineage.reflectGet after (.object id) = some (.normal (.object p),after) := by
  obtain ⟨direct,reflected⟩ := forwards args other allowed usable kind node parent
  obtain ⟨ran,made,query⟩ := new_target args other (selected readBack valid)
  exact ⟨_,_,direct.trans ran,reflected.trans ran,made,query⟩

theorem bad_target {target} (args : List V) (replacement : Option V)
    (invalid : constructible h target = false) :
    construct h target replacement args = some (.typeError,h) := by
  unfold construct
  rw [invalid]
  rfl

theorem bad_new_target {target replacement} (args : List V)
    (valid : constructible h target = true)
    (invalid : constructible h replacement = false) :
    construct h target (some replacement) args = some (.typeError,h) := by
  unfold construct
  rw [valid]
  dsimp only [Option.getD]
  rw [invalid]
  rfl

theorem body_runs {params body args} (exec : ordinary h i params body args = some (result,t)) :
    ∃ p id first actual u, prototypeFor h i Brand.ordinary.prototype = some p ∧
      h.allocate (Boxing.blank p) = (id,first) ∧
      argumentsObject first args = (actual,u) ∧
      runInits ⟨id,params,args,actual⟩ u body = some t ∧ result = .normal (.object id) := by
  rw [ordinary] at exec
  obtain ⟨p,selected,ok⟩ := unpack exec
  let id := h.nodes.length
  let first := (h.allocate (Boxing.blank p)).2
  let values := argumentsObject first args
  have go : ((do
      let u ← runInits ⟨id,params,args,values.1⟩ values.2 body
      return (.normal (.object id),u)) : ResultOf) = some (result,t) := by
    cases names : body.any writesName with
    | false => rw [names] at ok; exact ok
    | true =>
      rw [names] at ok
      dsimp only at ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,_,ok⟩ := unpack ok
      exact ok
  obtain ⟨_,ran,done⟩ := unpack go
  cases done
  exact ⟨p,id,first,(argumentsObject first args).1,(argumentsObject first args).2,selected,rfl,rfl,ran,rfl⟩
end JsProof.Test262.ObjectLineage
