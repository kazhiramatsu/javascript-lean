import Test262ArrayEffectsRealm

/-!
Use the same formal-parameter lookup and binary operators as the
callback interpreter. The supported relational comparisons are on two
Numbers. Logical OR returns its first truthy operand without evaluating
the right-hand side.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
abbrev Frame := CallbackScripts.Frame

def globalValue (h : Memory) (name : String) : Option V := do
  let o ← h.node global
  let .data v _ _ _ ← o.own (key name) | none
  return v

theorem global_get {h name v} (ok : globalValue h name = some v) :
    Get IteratorCells.invoke h global (key name) (.object global) h.nodes.length (.normal v,h) := by
  obtain ⟨o,found,more⟩ := unpack ok
  obtain ⟨d,own,eq⟩ := unpack more
  cases d with
  | accessor => cases eq
  | data =>
    cases eq
    cases n : h.nodes.length with
    | zero =>
      have empty : h.nodes = [] := List.eq_nil_of_length_eq_zero n
      rw [Heap.node,empty] at found
      cases found
    | succ => exact ⟨_,.own found own,.data⟩

def localValue (f : Frame) (name : String) :=
  CallbackScripts.parameter name f.params f.call.args

def lookup (f : Frame) (h : Memory) (name : String) :=
  localValue f name <|> globalValue h name

def Arg.eval (f : Frame) (h : Memory) : Arg → Option V
  | .data d => some (.primitive d)
  | .name x => lookup f h x

def compare (op : CallbackScripts.Operator) (x y : V) : Option V :=
  match op with
  | .strict _ => op.eval x y
  | .lt | .gt =>
    match x,y with
    | .primitive (.number _),.primitive (.number _) => op.eval x y
    | _,_ => none
  | _ => none

def Expr.eval (f : Frame) (h : Memory) : Expr → Option V
  | .leaf a => a.eval f h
  | .binary op a b => do compare op (← a.eval f h) (← b.eval f h)
  | .either left right => do
    let v ← left.eval f h
    if GeneratorMeta.truth v then return v
    right.eval f h

def destination (f : Frame) (h : Memory) (sub : Bool) (n : Nat) : Option Key := do
  guard (decide (lookup f h "obj" = some (.object source)))
  let .primitive (.number i) ← lookup f h "idx" | none
  let offset := if sub then Number.ofInt (-(Int.ofNat n)) else Number.ofNat n
  let index ← CallbackScripts.exactAdd i offset
  let k ← Arrays.asLength index
  guard (decide (k < Arrays.maxLength))
  return indexKey k

theorem computed {f h sub n k} (ran : destination f h sub n = some k) :
    lookup f h "obj" = some (.object source) ∧
    ∃ i j r, lookup f h "idx" = some (.primitive (.number i)) ∧
      CallbackScripts.exactAdd i (if sub then Number.ofInt (-(Int.ofNat n)) else Number.ofNat n)
        = some j ∧ Arrays.asLength j = some r ∧ r < Arrays.maxLength ∧ k = indexKey r := by
  obtain ⟨_,base,rest⟩ := unpack ran
  obtain ⟨v,hit,rest⟩ := unpack rest
  refine ⟨of_decide_eq_true (guarded base),?_⟩
  cases v with
  | primitive d =>
    cases d with
    | number i =>
      obtain ⟨j,sum,rest⟩ := unpack rest
      obtain ⟨r,nat,rest⟩ := unpack rest
      obtain ⟨_,bound,eq⟩ := unpack rest
      cases eq
      exact ⟨i,j,r,hit,sum,nat,of_decide_eq_true (guarded bound),rfl⟩
    | _ => cases rest
  | _ => cases rest

theorem shortCircuit {f h a b v} (first : Expr.eval f h a = some v)
    (truth : GeneratorMeta.truth v = true) :
    Expr.eval f h (.either a b) = some v := by
  rw [Expr.eval,first]
  dsimp only [Bind.bind,Option.bind]
  rw [truth]; rfl

theorem alias_global {f h} (localAbsent : localValue f "obj" = none)
    (actual : globalValue h "obj" = some (.object source)) :
    lookup f h "obj" = some (.object source) := by rw [lookup,localAbsent,actual]; rfl

theorem shadows {f h v} (localObject : localValue f "obj" = some v) :
    lookup f h "obj" = some v := by rw [lookup,localObject]; rfl
end JsProof.Test262.ArrayEffects
