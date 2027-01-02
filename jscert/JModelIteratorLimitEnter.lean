import JModelIteratorActionsObserve
import Test262IteratorLimit

/-!
Resolve take or drop, evaluate its supplied count and run the limit guard. The guard receives the current conversion hooks and the precise receiver. Only a valid record allocates a suspended helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorLimits
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorBox.Driver (Actions core driver byRequest property)
open IteratorStream (Source)
open IteratorPlan (Method staticRead)
open IteratorFrom (func)
open Iteration.Helper (Request)
open GeneratorMeta (V key)
open Keyed.Constructor (nextKey valueKey doneKey)
open Values (Datum Number)
variable {a : Actions} {i j : ObjectId} {h u : Memory} {r : Record}
open IteratorLimit (Count Drop Watch mode op context initial inherited)
open IteratorBoxing (helper)
open IteratorInner (extend)
open ConcatPlan (pack)

def argument (a : Actions) : Count → Code Memory (Actions × V)
  | .plain n => .done (a,.primitive (.number n))
  | .array xs => (FromClient.literal (.array xs)).bind fun v => .done (extend inherited a,v)
  | .method x v =>
    (emit (fun h : Memory => h.allocate func)).bind fun fn =>
      (emit (fun t : Memory => t.allocate
        {prototype := some root, properties := [(key x,.fresh (.object fn))]})).bind fun i =>
          .done (extend (IteratorLimit.literal fn i v) (extend inherited a),.object i)

theorem argument_eq (a : Actions) (cnt : Count) (h : Memory) :
    effect (argument a cnt) h = (IteratorLimit.argument a h cnt).map pack := by
  cases cnt with
  | array xs =>
    rw [argument,sequence,FromClient.literal_eq,IteratorLimit.argument]
    apply ConcatPlan.bind_map
    rintro ⟨v,t⟩
    rfl
  | _ => rfl

def start (takeOnly : Bool) (a : Actions) (i : ObjectId) (cnt : Count) : Code Memory ObjectId :=
  .read fun h =>
    insist (decide (staticRead h i (key (mode takeOnly).label) = some (.object (mode takeOnly).id))) <|
      (argument a cnt).bind fun (b,arg) =>
        (IteratorGate.enter (context b) .fixed .limit arg (.object i)).bind fun
          | .normal (some k,r) => .read fun t =>
            insist (!(data t).invalid) (helper r (op takeOnly k))
          | _ => .blocked "expected a valid converted limit and record"

theorem start_eq (takeOnly : Bool) (a : Actions) (i : ObjectId) (cnt : Count) (h : Memory) :
    effect (start takeOnly a i cnt) h = IteratorLimit.start takeOnly a h i cnt := by
  rw [start,effect,Flow.Linear.test,IteratorLimit.start]
  apply continue_eq
  rintro ⟨⟩
  rw [sequence,argument_eq]
  cases IteratorLimit.argument a h cnt with
  | none => rfl
  | some z =>
    obtain ⟨b,arg,t⟩ := z
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,pack]
    rw [sequence,IteratorGate.enter_eq]
    apply continue_eq
    rintro ⟨exit,u⟩
    cases exit with
    | normal result =>
      obtain ⟨k,r⟩ := result
      cases k with
      | some => dsimp only; rw [effect,Flow.Linear.test]; rfl
      | none => rfl
    | _ => rfl

theorem started {takeOnly : Bool} {cnt : Count} (ran : Ends (start takeOnly a i cnt) h j u) :
    Get (core a).call h i (key (mode takeOnly).label) (.object i) h.nodes.length
      (.normal (.object (mode takeOnly).id),h) ∧
      ∃ b arg t k r v, Ends (argument a cnt) h (b,arg) t ∧
        Iteration.Guard.Entered (context b) .fixed .limit t arg (.object i) (.normal (some k,r),v) ∧
        (data v).invalid = false ∧ Ends (helper r (op takeOnly k)) v j u := by
  rw [relation,Flow.Linear.runs_iff,start_eq] at ran
  obtain ⟨get,b,arg,t,k,r,v,converted,entered,valid,made⟩ := IteratorLimit.started ran
  refine ⟨get,b,arg,t,k,r,v,?_,entered,valid,?_⟩
  · rw [relation,Flow.Linear.runs_iff,argument_eq,converted]; rfl
  · cases made
    exact relation.mpr (Flow.Linear.runs_iff.mpr rfl)

end JsProof.JSCert.Registered.IteratorLimits
