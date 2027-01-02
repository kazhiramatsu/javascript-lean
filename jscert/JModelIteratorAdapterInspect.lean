import JModelIteratorObservedPair
import FlowClassLineage
import FlowClassPrototypeReached

/-!
The iterable test uses ordinary lookup. A positive instanceof answer is precise even on an arbitrary heap, while a failed walk cannot justify a checked negative answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorAdapt (ClassSpec Source Bad Contrast Test)
open IteratorPlan (iterProto iterCtor hidden)
open IteratorShape (fromId ordinaryFunction functionProto)
open IteratorStream (iteratorKey listProto)
open Iteration.From (Handle)
open IteratorFrom (initial cfg)
open IteratorObserved (Field)
variable {fixed yes derived : Bool} {spec : ClassSpec} {src : Source} {mark : Test}
  {j c : ObjectId} {v : V} {w : Handle} {exit : Objects.Completion Handle} {q : Contrast}
open Flow.PrototypeGraph (contains contains_effect reaches_bounded)

def iterable (i : ObjectId) : Code Memory Bool :=
  .read fun h => (Flow.OrdinaryAccess.lookup i iteratorKey h.nodes.length).bind fun hit => .done hit.isSome

theorem iterable_eq (i : ObjectId) (h : Memory) :
    effect (iterable i) h =
      (IteratorAdapt.inspect h i .iterable).map (fun b => (b,h)) := by
  rw [iterable,effect,sequence,Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..),IteratorAdapt.inspect]
  cases Objects.search h i iteratorKey h.nodes.length <;> rfl

def query (i : ObjectId) : Test → Code Memory Bool
  | .iterable => iterable i
  | .instanceOf => contains i iterProto

theorem query_iff :
    Ends (query i mark) h yes h ↔ IteratorAdapt.inspect h i mark = some yes := by
  have eq : effect (query i mark) h =
      (IteratorAdapt.inspect h i mark).map (fun b => (b,h)) := by
    cases mark with
    | iterable => exact iterable_eq i h
    | instanceOf => exact contains_effect i iterProto h
  rw [relation,Flow.Linear.runs_iff,eq]
  cases IteratorAdapt.inspect h i mark with
  | none => constructor <;> intro bad <;> cases bad
  | some b =>
    change some (b,h) = some (yes,h) ↔ _
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq]

def Probe (fixed : Bool) (h : Memory) (i : ObjectId) (yes : Bool) (mark : Test) :=
  if fixed then Ends (query i mark) h yes h
  else match mark with
    | .iterable => Ends (iterable i) h yes h
    | .instanceOf => yes = true ↔ Ends (contains i iterProto) h true h

theorem inspect_iff :
    Probe false h i yes mark ↔ IteratorAdapt.Inspected h i yes mark := by
  refine ⟨?_,?_⟩
  · intro got
    cases mark with
    | iterable => exact IteratorAdapt.inspected (query_iff.mp got)
    | instanceOf =>
      exact got.trans ((query_iff (mark:=.instanceOf)).trans reaches_bounded)
  · intro got
    cases mark with
    | iterable =>
      obtain ⟨x,found,rfl⟩ := got
      apply (query_iff (mark:=.iterable)).mpr
      rw [IteratorAdapt.inspect,Objects.search_iff.mp found]
      rfl
    | instanceOf =>
      exact got.trans (reaches_bounded.symm.trans (query_iff (mark:=.instanceOf)).symm)

theorem strict_probe :
    Probe true h i yes mark ↔ IteratorAdapt.inspect h i mark = some yes := query_iff

theorem projected (ok : Probe true h i yes mark) : Probe false h i yes mark :=
  inspect_iff.mpr (IteratorAdapt.inspected (strict_probe.mp ok))

theorem unavailable (missing : h.node i = none) :
    Probe false h i false .instanceOf ∧ ¬Probe true h i false .instanceOf := by
  constructor
  · apply inspect_iff.mpr
    constructor
    · intro no; cases no
    · intro reach
      cases reach with
      | edge hit _ | step hit _ _ => rw [missing] at hit; cases hit
  · intro ok
    have bad := strict_probe.mp ok
    rw [IteratorAdapt.inspect,Lineage.contains,missing] at bad
    cases bad

end JsProof.JSCert.Registered.IteratorAdapters
