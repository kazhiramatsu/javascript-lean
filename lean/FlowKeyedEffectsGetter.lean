import FlowKeyedEffectsHooks
import FlowClassOrdinaryGet

/-!
Accessors keep the original receiver on inherited reads. A size getter
records the property access and then allocates a distinct conversion
object. The has and keys getters can modify the receiver table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


abbrev Hook := Code World (Objects.Completion V)

def extra : Projection Effects World :=
  projection Heap.extra (fun h s => {h with extra := s})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def method (i : ObjectId) : Option (List Edit) → Hook
  | none => .done .typeError
  | some es =>
    (extra.lift id (edits es)).bind fun _ => .done (.normal (.object i))

theorem method_eq (i : ObjectId) (es : List Edit) (h : World) :
    effect (method i (some es)) h = some (.normal (.object i),notes h es) := by
  rw [method,resume,lift_store,edits_eq];rfl

def getterPlan (p : Layout) (arg : Protocol) :
    Flow.OrdinaryAccess.Dispatcher Effects Empty Empty :=
  fun fn self args =>
  if self = .object p.self ∧ args = [] then
    if fn = p.sizeGetter then
      match arg.coerced with
      | none => .done .typeError
      | some (label,_) =>
        (modify fun h => event h label).bind fun _ =>
        .read fun t =>
          let (i,u) := t.allocate (sizeObject p)
          .write u (.done (.normal (.object i)))
    else if fn = p.hasGetter then method p.hasFn arg.getHas
    else if fn = p.keysGetter then method p.keysFn arg.getKeys
    else .done .typeError
  else .done .typeError

theorem getter_eq (p : Layout) (arg : Protocol) (fn : ObjectId) (self : V) (args : List V)
    (h : World) : effect (getterPlan p arg fn self args) h = some (getter p arg fn self args h) := by
  rw [getterPlan,getter]
  split
  · split
    · cases arg.coerced <;> rfl
    · split
      · cases arg.getHas with
        | none => rfl
        | some => exact method_eq ..
      · split
        · cases arg.getKeys with
          | none => rfl
          | some => exact method_eq ..
        · rfl
  · rfl

theorem dispatches (p : Layout) (arg : Protocol) :
    Flow.OrdinaryAccess.Dispatches machine (getterPlan p arg) (getter p arg) := by
  intro fn self args h r t
  change Flow.Runs machine (getterPlan p arg fn self args) h r t ↔
    some (getter p arg fn self args h) = some (r,t)
  rw [runs_iff,getter_eq]

def read (p : Layout) (arg : Protocol) (i : ObjectId) (k : Key) : Hook :=
  .read fun h => Flow.OrdinaryAccess.get (getterPlan p arg) i k (.object i) h.nodes.length

theorem read_eq (p : Layout) (arg : Protocol) (i : ObjectId) (k : Key) (h : World) :
    effect (read p arg i k) h = KeyedEffects.get p arg h i k :=
  implementation_eq (Flow.OrdinaryAccess.get_iff (dispatches p arg) ..) h

end JsProof.Test262.KeyedEffectsComposition
