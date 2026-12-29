import Test262IteratorGuestResume

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestLazy
open Objects Values
open IteratorGuest
open IteratorTrace (Memory)
open IteratorForeign (home)
open IteratorRealms (prototypeRead prototype_read PrototypeRead values Source source)
open IteratorRealmResult (items)
open IteratorLazy (select Selected selected)

structure Program where
  rows : List Row
  input : List Nat
  expected : List Nat
  done : Bool
  last : IteratorFrom.ObjectResult
  deriving Repr, Lean.ToExpr

def checks (p : Program) :=
  (items p.expected).map (fun d => IteratorFrom.ObjectResult.mk p.done d) ++ [p.last]

def run (p : Program) (b : Bound) (h : Memory) : Option Memory := do
  let (i,t) ← values h (items p.input)
  let (j,u) ← enter arrays .guest .borrowed b t i
  let v ← select u ((items p.expected).map Objects.Value.primitive)
  loop (fun g x => direct .guest (hooks arrays b) x j g) (checks p) v

def Ran (p : Program) (b : Bound) (h out : Memory) :=
  ∃ i t j u v, Source h (items p.input) i t ∧ Enter arrays .guest .borrowed b t i j u ∧
    Selected u ((items p.expected).map Objects.Value.primitive) v ∧
    Each (fun g x => Direct .guest (hooks arrays b) x j g) (checks p) v out

theorem ran {p b h out} (ok : run p b h = some out) : Ran p b h out := by
  obtain ⟨⟨i,t⟩,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,d,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,e,f⟩ := Assign.bind_some_iff.mp rest
  exact ⟨i,t,j,u,v,source a,entered d,selected e,each (f := fun g x => direct .guest (hooks arrays b) x j g)
    (p := fun g x => Direct .guest (hooks arrays b) x j g) (fun hit => direct_ok hit) f⟩

def execute (p : Program) : Option Memory := do
  let (bs,h) ← matrix home p.rows
  loop (run p) bs h

def check (p : Program) := prototypeRead home .guest && (execute p).isSome

def Verified (p : Program) := PrototypeRead home .guest ∧
  ∃ bs h u, Matrix home p.rows bs h ∧ Each (Ran p) bs h u

theorem executed {p u} (got : prototypeRead home .guest = true) (ok : execute p = some u) : Verified p := by
  obtain ⟨⟨bs,h⟩,built,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨prototype_read got,bs,h,u,prepared built,each ran done⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨got,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases e : execute p with
  | none => rw [e] at ok; cases ok
  | some => exact executed got e

end JsProof.Test262.IteratorGuestLazy
