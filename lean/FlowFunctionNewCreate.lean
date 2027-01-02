import FlowEvalMetaBase
import FlowClassOrdinarySet
import FlowClassPrototypeWalk
import Test262FunctionNew

/-!
MakeConstructor in the ordinary function projection. This heap gives
the prototype the first reserved address. Its constructor points to
the next address. Both objects receive fresh own properties without
calling inherited setters. The ordinary Get and Set plans below are
also available to subsequent function-body evaluations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNewComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Calls Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionNew (Form Store Reading Mode string)
variable {S : Type} {h t u : Heap S} {call : Calls S} {i j : ObjectId}
  {x y : V} {mode : Mode} {p : FunctionNew.Program}

open EvalBaseComposition (fresh fresh_eq)
open FunctionNew (ordinaryPrototype ordinaryFunction)

def ordinary (name : String) (arity : Nat) : Code (Heap S) ObjectId := .read fun h =>
  (fresh (ordinaryPrototype (h.nodes.length+1))).bind fun proto =>
    fresh (ordinaryFunction name arity proto)

theorem ordinary_eq (name arity) (h : Heap S) :
    effect (ordinary name arity) h = some (FunctionNew.ordinary h name arity) := rfl

theorem ordinary_iff {name arity} :
    Trace (ordinary name arity) h i t ↔ FunctionNew.ordinary h name arity = (i,t) := by
  rw [Trace,trace_iff,ordinary_eq,Option.some.injEq]

theorem paired {name arity} (made : Trace (ordinary name arity) h i t) :
    let proto := h.nodes.length
    i = proto+1 ∧ h.node proto = none ∧ h.node i = none ∧
    t.node proto = some (ordinaryPrototype i) ∧
    t.node i = some (ordinaryFunction name arity proto) ∧
    (∀ j o, h.node j = some o → t.node j = some o) ∧ t.extra = h.extra := by
  have ok := FunctionNew.pair h name arity
  rw [ordinary_iff.mp made] at ok; exact ok

def read (call : Calls S) (i : ObjectId) (k : Key) (fuel : Nat) : Code (Heap S) V :=
  (AnnexIteration.read call i k (.object i) fuel).bind fun
  | .normal v => .done v
  | _ => .blocked "abrupt read"

theorem read_iff {k fuel} : Trace (read call i k fuel) h x t ↔
    Objects.Get call h i k (.object i) fuel (.normal x,t) := by
  constructor
  · intro ran
    obtain ⟨c,u,first,last⟩ := bind_iff.mp ran
    cases c with
    | normal v =>
      obtain ⟨rfl,rfl⟩ := done_iff.mp last
      exact AnnexIteration.read_iff.mp first
    | _ => cases Flow.VM.execution_iff.mp last
  · intro seen
    exact bind_iff.mpr ⟨_,_,AnnexIteration.read_iff.mpr seen,done_iff.mpr ⟨rfl,rfl⟩⟩

def put (call : Calls S) (i : ObjectId) (k : Key) (v : V) (fuel : Nat) :
    Code (Heap S) Unit :=
  (Flow.OrdinaryAccess.set (AnnexIteration.fire call) i k v (.object i) fuel).bind fun
  | .normal true => .done ()
  | _ => .blocked "assignment failed"

theorem put_iff {k fuel} : Trace (put call i k x fuel) h () t ↔
    Objects.Set call h i k x (.object i) fuel (.normal true,t) := by
  constructor
  · intro ran
    obtain ⟨c,u,first,last⟩ := bind_iff.mp ran
    rcases c with (_|_)|_|_ <;> try cases Flow.VM.execution_iff.mp last; done
    cases (done_iff.mp last).2
    exact Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff (AnnexIteration.models call) ..).mp
      (Flow.VM.execution_iff.mp first))
  · intro set
    exact bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mpr
      ((Flow.OrdinaryAccess.set_iff (AnnexIteration.models call) ..).mpr (Objects.set_iff.mp set)),
      done_iff.mpr ⟨rfl,rfl⟩⟩

def contains (i j : ObjectId) : Code (Heap S) Bool := .read fun h =>
  fetch (h.node i) fun o => Flow.PrototypeGraph.walk j o.prototype h.nodes.length

theorem contains_eq (i j) (h : Heap S) : effect (contains i j) h =
    (Objects.Lineage.contains h i j).map fun b => (b,h) := by
  rw [contains,effect,Objects.Lineage.contains]
  cases h.node i with
  | none => rfl
  | some o => exact implementation_eq (Flow.PrototypeGraph.walk_iff ..) h

end JsProof.Test262.FunctionNewComposition
