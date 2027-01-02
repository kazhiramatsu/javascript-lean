import JModelIteratorApplyDispatch

/-!
Read each atom in its source state. Symbol creation allocates a distinct identity, whereas new Symbol fails without reaching a method. Argument effects on the heap do not reset the shared value or the symbol pool.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorApply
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

open IteratorInputs (Atom)
abbrev Env := IteratorInputs.State
open Keyed.Constructor (nextKey)
open IteratorTrace (array)

def heap : Flow.Linear.Cell Env Memory where
  get s := s.heap
  put s h := {s with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem embedded {A : Type} {p : Code Memory A} {s t : Env} {v : A} :
    Ends (heap.embed p) s v t ↔ ∃ u, Ends p s.heap v u ∧ {s with heap := u} = t :=
  AsyncMachine.frame heap

def demand : Atom → Code Env (Objects.Completion V)
  | .scalar d => .done (.normal (.primitive d))
  | .symbol d => .read fun s =>
    let cell := Symbols.Cell.localId s.symbols.length d
    .write {s with symbols := cell :: s.symbols} (.done (.normal (.symbol (Symbols.next s.symbols))))
  | .newSymbol _ => .done .typeError
  | .plain => heap.embed (emit fun h => IteratorTrace.allocate h {prototype := some root})
  | .broken d => heap.embed (emit fun h => IteratorTrace.allocate h
      {prototype := some root,properties := [(nextKey,.data (.primitive d) true true true)]})
  | .array => heap.embed (emit fun h => array h [])
  | .iterator => heap.embed ((emit IteratorInputs.emptyIterator).bind fun v => .done (.normal v))
  | .shared => .read fun s => fetch s.localValue fun v => .done (.normal v)
  | .fn => .done (.normal (.object IteratorInputs.callback))
  | .prototype => .done (.normal (.object IteratorPlan.iterProto))

theorem demand_eq (x : Atom) (s : Env) : effect (demand x) s = IteratorInputs.demand s x := by
  cases x with
  | shared =>
    rw [demand,effect,Flow.Linear.lookup,IteratorInputs.demand]
    cases s.localValue <;> rfl
  | _ => rfl

theorem demand_iff {x : Atom} {s t : Env} :
    Ends (demand x) s result t ↔ IteratorInputs.demand s x = some (result,t) := by
  rw [relation,Flow.Linear.runs_iff,demand_eq]

theorem distinct {d} {s t : Env} {j : SymbolId}
    (hit : Ends (demand (.symbol d)) s (.normal (.symbol j)) t) :
    Symbols.atId j t.symbols = some (.localId s.symbols.length d) ∧
    Symbols.atId j s.symbols = none ∧ t.heap = s.heap :=
  IteratorInputs.symbol_fresh (demand_iff.mp hit)

end JsProof.JSCert.Registered.IteratorApply
