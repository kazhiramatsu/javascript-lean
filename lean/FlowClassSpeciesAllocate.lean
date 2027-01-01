import FlowClassSpeciesConstruct

/-! CreateDataPropertyOrThrow bypasses inherited setters. The
    resulting array's length follows the array exotic definition rule. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def define (id k : Nat) (value : V) : ResultCode Unit :=
  .read fun h => fetch (h.node id) fun o =>
    let key := Assign.indexKey k
    if !(writable o key) then .done .typeError
    else if h.extra.arrays.contains id then
      fetch (Arrays.lengthOf o) fun p =>
        match Arrays.defineSlot o p.1 p.2 key (.fresh value) with
        | none => .done .typeError
        | some next => .write (h.setNode id next) (.done (.normal ()))
    else .write (h.setNode id (o.put key (.fresh value))) (.done (.normal ()))

theorem define_effect (id k value h) :
    effect (define id k value) h = SpeciesScripts.define h id k value := by
  rw [define,effect,SpeciesScripts.define]
  apply Reads.visit
  intro o
  dsimp only
  cases writable o (Assign.indexKey k) with
  | false => rfl
  | true =>
    cases h.extra.arrays.contains id with
    | false => rfl
    | true =>
      apply Reads.visit
      rintro ⟨size,w⟩
      dsimp only
      cases Arrays.defineSlot o size w (Assign.indexKey k) (.fresh value) <;> rfl

def methods : Flow.SpeciesChoice.Methods State Empty Empty :=
  ⟨brand,load,fresh,construct⟩

theorem models : Flow.SpeciesChoice.Models machine methods species where
  isArray i := by
    intro h o t
    rw [Flow.Linear.runs_iff,show methods.isArray i = brand i from rfl,brand_effect]
    rfl
  get i k := by
    intro h o t
    rw [Flow.Linear.runs_iff,show methods.get i k = load i k from rfl,load_effect]
    rfl
  fresh n := by
    intro h o t
    rw [Flow.Linear.runs_iff,show methods.fresh n = fresh n from rfl,fresh_effect]
    rfl
  construct i n := by
    intro h o t
    rw [Flow.Linear.runs_iff,show methods.construct i n = construct i n from rfl,construct_effect]
    rfl

def allocate (id n : Nat) : ResultCode ObjectId :=
  Flow.SpeciesChoice.create methods species id n

theorem allocate_effect (id n h) :
    effect (allocate id n) h = ArraySpecies.create species h id n :=
  Flow.Linear.effect_of_implements (Flow.SpeciesChoice.create_iff models id n) h

theorem allocation {i n h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (allocate i n) h)
      (Flow.VM.start (.done out) t) ↔ ArraySpecies.Creates species h i n (out,t) :=
  Flow.SpeciesChoice.trace_iff models

end JsProof.Test262.SpeciesScripts.SpeciesFlow
