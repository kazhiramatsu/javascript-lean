import ObjectArrayFromRules
import ObjectAssignBox

/-!
ECMA-262 (2025) §§7.3.3, 7.3.10 and 23.1.2.1.
An ordinary String prototype supplies a callable iterator method.
Lookup boxes the source, yet both GetV and Call preserve the original
primitive receiver. The merged suffix starts at GetIteratorDirect.
Only the no-mapper, normally acquired iterator prefix is admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom.TextSource
variable {S : Type}

def input (x : Text) : Value := .primitive (.text x)

def context (ctor : Value) (symbol : SymbolId) (x : Text) : Context where
  constructor := ctor
  items := input x
  symbol

structure Entry (S : Type) where
  target : ObjectId
  iterator : ObjectId
  heap : Heap S

def openIt (ops : Ops S) (box : Assign.Boxing S) (ctor : Value) (symbol : SymbolId)
    (h : Heap S) (x : Text) : Option (Entry S) := do
  let (.normal i,t) ← box h (input x) | none
  let (.normal (.object fn),u) ← get ops.hooks.call t i (.symbol symbol) (input x) t.nodes.length | none
  guard (ops.hooks.callable u fn)
  let (.normal a,v) ← ops.construct u ctor none | none
  let (.normal (.object it),z) := call ops v (input x) [] (.object fn) | none
  return ⟨a,it,z⟩

inductive Opened (ops : Ops S) (box : Assign.Boxing S) (ctor : Value) (symbol : SymbolId)
    (h : Heap S) (x : Text) : Entry S → Prop where
  | start (boxed : box h (input x) = some (.normal i,t))
      (found : Get ops.hooks.call t i (.symbol symbol) (input x) t.nodes.length
        (.normal (.object fn),u))
      (ready : ops.hooks.callable u fn = true)
      (built : ops.construct u ctor none = some (.normal a,v))
      (opened : call ops v (input x) [] (.object fn) = (.normal (.object it),z)) :
      Opened ops box ctor symbol h x ⟨a,it,z⟩

def run (ops : Ops S) (box : Assign.Boxing S) (ctor : Value) (symbol : SymbolId)
    (budget : Nat) (h : Heap S) (x : Text) : Option (End S) := do
  let e ← openIt ops box ctor symbol h x
  ArrayFrom.run (context ctor symbol x) ops budget e.heap (.capture e.target e.iterator)

def Steps (ops : Ops S) (box : Assign.Boxing S) (ctor : Value) (symbol : SymbolId)
    (h : Heap S) (x : Text) (out : End S) : Prop :=
  ∃ e, Opened ops box ctor symbol h x e ∧
    Runs (context ctor symbol x) ops e.heap (.capture e.target e.iterator) out

variable {ops : Ops S} {box : Assign.Boxing S} {ctor : Value} {symbol : SymbolId}
  {h : Heap S} {x : Text} {out : End S} {e : Entry S} {budget : Nat}

theorem open_iff : openIt ops box ctor symbol h x = some e ↔ Opened ops box ctor symbol h x e := by
  constructor
  · intro ok
    obtain ⟨⟨s,_⟩,boxed,rest⟩ := Assign.bind_some_iff.mp ok
    cases s with
    | normal i =>
      obtain ⟨⟨r,u⟩,found,rest⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | normal f =>
        cases f with
        | object fn =>
          obtain ⟨⟨⟩,allowed,rest⟩ := Assign.bind_some_iff.mp rest
          have yes : ops.hooks.callable u fn = true := by
            unfold guard at allowed
            split at allowed
            next hit => exact hit
            · cases allowed
          obtain ⟨⟨result,v⟩,built,rest⟩ := Assign.bind_some_iff.mp rest
          cases result with
          | normal a =>
            cases ran : call ops v (input x) [] (.object fn) with
            | mk status z =>
              dsimp only at rest
              rw [ran] at rest
              cases status with
              | normal val =>
                cases val <;> cases rest
                exact .start boxed (get_iff.mpr found) yes built ran
              | _ => cases rest
          | _ => cases rest
        | _ => cases rest
      | _ => cases rest
    | _ => cases rest
  · intro ok
    cases ok with
    | start boxed found ready built opened =>
      refine Assign.bind_some_iff.mpr ⟨_,boxed,?_⟩
      refine Assign.bind_some_iff.mpr ⟨_,get_iff.mp found,?_⟩
      dsimp only
      rw [ready]
      refine Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
      refine Assign.bind_some_iff.mpr ⟨_,built,?_⟩
      dsimp only
      rw [opened];rfl

theorem sound (ok : run ops box ctor symbol budget h x = some out) :
    Steps ops box ctor symbol h x out := by
  obtain ⟨e,ready,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨e,open_iff.mp ready,ArrayFrom.sound ran⟩

theorem Steps.complete (steps : Steps ops box ctor symbol h x out) :
    ∃ limit, ∀ n, limit ≤ n → run ops box ctor symbol n h x = some out := by
  obtain ⟨e,ready,ran⟩ := steps
  obtain ⟨n,done⟩ := ran.complete
  exact ⟨n,fun _ bound => Assign.bind_some_iff.mpr ⟨e,open_iff.mpr ready,done _ bound⟩⟩

theorem Steps.unique {other : End S} (a : Steps ops box ctor symbol h x out)
    (b : Steps ops box ctor symbol h x other) : out = other := by
  obtain ⟨e,one,run⟩ := a
  obtain ⟨f,two,run'⟩ := b
  cases Option.some.inj ((open_iff.mpr one).symm.trans (open_iff.mpr two))
  exact run.unique run'

end ArrayFrom.TextSource

end JsProof.Objects.Iteration
