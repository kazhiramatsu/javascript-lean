import Test262IteratorForeignWrapper
import Test262IteratorLazy

/-! Ordinary iterator method matrices. Every row has its own
array, and each arrow is allocated once. Both loops can read the
same captured function identity. The array checks include one extra
pure terminal observation on each private two-element array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuest
open Objects Values
open GeneratorMeta (V str num guarded)
open IteratorPlan (Method)
open IteratorTrace (Memory)
open IteratorLazy (select Selected selected)

inductive Param where
  | identity | truth | wrap | finite (n : Nat) | infinity
  deriving Repr, Lean.ToExpr

structure Row where
  method : Method
  param : Param
  deriving Repr, Lean.ToExpr

structure Bound where
  row : Row
  arg : V
  id : ObjectId

def argument (h : Memory) : Param → V × Memory
  | .finite n => (.primitive (.number (.ofNat n)),h)
  | .infinity => (.primitive (.number .posInfinity),h)
  | _ =>
    let (i,t) := h.allocate IteratorShape.ordinaryFunction
    (.object i,t)

def install (h : Memory) : List Row → Option (List Bound × Memory)
  | [] => some ([],h)
  | q :: qs => do
    let (arg,t) := argument h q.param
    let u ← select t [str q.method.label,arg]
    let (bs,v) ← install u qs
    return (⟨q,arg,t.nodes.length⟩ :: bs,v)

inductive Installed : Memory → List Row → List Bound → Memory → Prop where
  | nil : Installed h [] [] h
  | cons : argument h q.param = (arg,t) →
      Selected t [str q.method.label,arg] u → Installed u qs bs v →
      Installed h (q :: qs) (⟨q,arg,t.nodes.length⟩ :: bs) v

theorem installed {h qs bs v} (ok : install h qs = some (bs,v)) : Installed h qs bs v := by
  induction qs generalizing h bs with
  | nil => cases ok; exact .nil
  | cons q qs ih =>
    rw [install] at ok
    cases e : argument h q.param with
    | mk arg t =>
      rw [e] at ok
      obtain ⟨u,a,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨cs,s⟩,b,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact .cons e (selected a) (ih b)

def matrix (h : Memory) (qs : List Row) : Option (List Bound × Memory) := do
  let (bs,u) ← install h qs
  let v ← select u (bs.map fun b => .object b.id)
  return (bs,v)

def Matrix (h : Memory) (qs : List Row) (bs : List Bound) (v : Memory) :=
  ∃ u, Installed h qs bs u ∧ Selected u (bs.map fun b => .object b.id) v

theorem prepared {h qs bs v} (ok : matrix h qs = some (bs,v)) : Matrix h qs bs v := by
  obtain ⟨⟨cs,u⟩,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,b,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨u,installed a,selected b⟩

end JsProof.Test262.IteratorGuest
