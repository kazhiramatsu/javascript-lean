import FlowGlobalIdentityCell
import FlowLinearFetch
import FlowWithEvalReference
import FlowDeleteOperator
import Test262GlobalTop

/-!
Generalize the script-var cell operations to an arbitrary object index
and heap. Introduction checks extensibility. Initialization checks the
exact writable slot before the ordinary assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalTopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Objects.TopLevel (varProperty)
open GlobalTop (Store V context blank fixed absent global namedX)
open Directive (key number)
open FunctionNewComposition (read read_iff put put_iff)
open WithEvalComposition (resolve resolve_eq access access_eq)
abbrev Script := GlobalTop.Program
variable {S : Type} {w u : Heap S} {i : ObjectId} {k : Key} {v : V}
  {strict : Bool} {mode : Option Bool} {p : Script} {h t : Store} {n : Nat}

open Objects.GlobalVar (introduce Introduced introduced Placed placed)
open Objects.TopLevel (declare_script own_operations)

def reserve (i : ObjectId) (k : Key) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    insist ((o.own k).isNone && o.extensible) <|
      .write (h.setNode i (o.put k (varProperty .undef))) (.done ())

theorem reserve_eq (i k) (h : Heap S) : store (reserve i k) h = introduce i h k := by
  rw [reserve,store_read,store_fetch,introduce]
  apply continue_eq;intro o
  cases ((o.own k).isNone && o.extensible) <;> rfl

theorem reserve_iff (strict : Bool) :
    Trace (reserve i k) w () u ↔ Introduced i strict w k u := by
  rw [Trace,store_trace,reserve_eq]
  refine ⟨fun run => introduced run strict,?_⟩
  rintro ⟨o,_,node,empty,ext,decl,rfl,_⟩
  cases Option.some.inj (decl.symm.trans (declare_script rfl empty ext strict))
  rw [introduce,node]
  dsimp only [Bind.bind,Option.bind]
  rw [empty,ext];rfl

def place (call : Calls S) (i : ObjectId) (k : Key) (v : V) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    require (o.own k = some (varProperty .undef)) (put call i k v 1)

theorem place_iff {call : Calls S} (strict : Bool) :
    Trace (place call i k v) w () u ↔ Placed i call strict w k v u := by
  rw [Trace,Flow.VM.execution_iff,place,Flow.Runs.read_iff,fetch_runs]
  constructor
  · rintro ⟨o,found,step⟩
    obtain ⟨own,write⟩ := require_iff.mp step
    have set := put_iff.mp (Flow.VM.execution_iff.mpr write)
    cases set.deterministic (own_operations call found .undef own v).2
    apply placed _ _ strict
    refine Objects.Assign.bind_some_iff.mpr ⟨o,found,?_⟩
    rw [guard,ite_eq_left own];rfl
  · rintro ⟨_,_,found,own,_,set,_⟩
    exact ⟨_,found,require_iff.mpr ⟨own,Flow.VM.execution_iff.mp (put_iff.mpr set)⟩⟩

def init (call : Calls S) (i : ObjectId) (k : Key) (v : V) : Code (Heap S) Unit :=
  (reserve i k).bind fun _ => place call i k v

theorem init_iff {call : Calls S} (strict : Bool) :
    Trace (init call i k v) w () u ↔
      ∃ mid, Introduced i strict w k mid ∧ Placed i call strict mid k v u := by
  rw [init,then_iff]
  exact exists_congr fun _ => and_congr (reserve_iff strict) (place_iff strict)

theorem initialized (k : Key) (v : V) :
    store (init absent 0 k v) blank = some (fixed k v) :=
  store_trace.mp ((init_iff false).mpr ⟨_,GlobalTop.initialized false k v⟩)

end JsProof.Test262.GlobalTopComposition
