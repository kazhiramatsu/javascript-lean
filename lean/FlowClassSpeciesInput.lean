import FlowClassSpeciesAllocate
import FlowClassEventsMap

/-! Initializers run on one heap in evaluation order. A nested literal
    allocates its inner array before the outer one. Proxy identity is retained. -/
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

def scalar (v : Scalar) : Code Values.Datum := fetch v.eval .done

def array (items : List Scalar) (nested : Bool) : Code V :=
  (Flow.Events.compile scalar items).bind fun values =>
  (Flow.Plan.action (fun h => vector h (values.map Objects.Value.primitive)) "array literal").bind fun i =>
    if nested then
      (Flow.Plan.action (fun h => vector h [.object i]) "outer array").bind fun j => .done (.object j)
    else .done (.object i)

theorem array_effect (items nested h) :
    effect (array items nested) h = literal h items nested := by
  rw [array,literal]
  apply (Flow.Linear.Query.mapped_reads
    (op := scalar) (f := SearchScripts.Scalar.eval) (s := h) (fun x => Reads.take x.eval) items).then_do
  intro values
  apply receiving (Flow.Linear.action _ _ _)
  intro id t
  cases nested with
  | false => rfl
  | true =>
    dsimp only
    rw [ite_eq_left rfl,ite_eq_left rfl]
    apply receiving (Flow.Linear.action _ _ _)
    intros
    rfl

def input : Initializer → Code V
  | .scalar x => fetch x.eval fun value => .done (.primitive value)
  | .named id => .read fun h => fetch (lookup h id) .done
  | .array items nested => array items nested
  | .record len =>
    let o := match len with
      | none => plainObject
      | some n => plainObject.put Assign.lengthKey (.fresh (index n))
    (emit fun h => h.allocate o).bind fun i => .done (.object i)
  | .routine n b => (emit fun h => allocateFunction h n b).bind fun i => .done (.object i)
  | .descriptor code =>
    (emit fun h => allocateFunction h 0 code).bind fun fn =>
    (emit fun h => h.allocate (plainObject.put descKey (.fresh (.object fn)))).bind
      fun id => .done (.object id)
  | .revocable => (Flow.Plan.action (fun h => vector h []) "proxy target").bind
      fun target => emit fun t => revocable t target
  | .forward name => .read fun h => fetch (objectNamed h name) fun id =>
    (emit fun s => proxy s id).bind fun inner =>
    (emit fun s => proxy s inner).bind fun outer => .done (.object outer)
  | .foreign useArray => .read fun h => insist h.extra.foreign.isNone <|
    .write (foreignHeap h) <| .read fun t =>
      fetch t.extra.foreign fun p => .done (.object (if useArray then p.1 else p.2))

theorem input_effect (init h) : effect (input init) h = Initializer.eval h init := by
  cases init with
  | scalar x =>
    rw [input,Initializer.eval]
    exact Reads.visit fun _ => rfl
  | named id =>
    rw [input,effect,Initializer.eval]
    exact Reads.visit fun _ => rfl
  | array items nested => exact array_effect items nested h
  | record | routine | descriptor => rfl
  | revocable =>
    rw [input,Initializer.eval]
    apply receiving (Flow.Linear.action _ _ _)
    intros
    rfl
  | forward name =>
    rw [input,effect,Initializer.eval]
    exact Reads.visit fun _ => rfl
  | foreign useArray =>
    rw [input,effect,Initializer.eval]
    apply allowed
    intro _
    rw [effect,effect]
    apply Reads.visit
    rintro ⟨a,o⟩
    rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow
