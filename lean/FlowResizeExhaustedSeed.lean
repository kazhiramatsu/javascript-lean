import FlowLinearIsolate
import FlowTypedCallbackWriteIndexed
import FlowDataViewEvents
import Test262TypedRABExhausted

/-! Preserve the source order of the initial indexed assignments
for every admissible conversion hook and caller heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeExhausted
open TypedRABExhausted (iteratorId Command Pair)
open IteratorResize (layout)
open IteratorIndexed (Level base)
open Objects.Iteration
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABExhausted.Program} {le done : Bool} {b t : Block}
  {w z : Level} {i j n : Nat} {v : Values.Datum} {q : Pair} {xs ys : List Command}
open Objects.Assign (indexKey)
open TypedRABExhausted (openBlock)
open TypedArrayWrite (Primitive)
open TypedWriteComposition (indexed indexed_iff)
variable {S : Type} {h : Objects.Heap S} {values : List Nat}

def Wrote (p : TypedRABExhausted.Program) (le : Bool) (i n : Nat) (b t : Block) :=
  t.size = b.size ∧ t.maximum = b.maximum ∧
  ∀ {S : Type} (hook : Primitive S) (h : Objects.Heap S),
    Trace (indexed hook (p.view le) (indexKey i) (Indexed.number n)) (openBlock b h)
      (.normal true) (openBlock t h)

theorem wrote_iff : Wrote p le i n b t ↔ TypedRABExhausted.Wrote p le i n b t :=
  and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun ok _ hook call h => indexed_iff.mp (ok hook h) call,
     fun ok _ hook h => indexed_iff.mpr fun call => ok hook call h⟩)

def Stores (p : TypedRABExhausted.Program) (le : Bool) :
    Nat → List Nat → Block → Block → Prop
  | _,[],b,t => b = t
  | i,n::ns,b,t => ∃ u, Wrote p le i n b u ∧ Stores p le (i+1) ns u t

theorem stores_iff : Stores p le i values b t ↔ TypedRABExhausted.Initialized p le i values b t := by
  constructor
  · induction values generalizing b i with
    | nil => intro eq; rw [Stores] at eq; exact eq ▸ .nil
    | cons _ _ ih =>
      rintro ⟨_,one,more⟩
      exact .put (wrote_iff.mp one) (ih more)
  · intro h
    induction h with
    | nil => rfl
    | put one _ ih => exact ⟨_,wrote_iff.mpr one,ih⟩

def seed (p : TypedRABExhausted.Program) (le : Bool) (hook : Primitive S) :
    Nat → List Nat → Code (TypedArrayWrite.State S) Unit
  | _,[] => .done ()
  | i,n::ns =>
    (indexed hook (p.view le) (indexKey i) (Indexed.number n)).bind fun out =>
      require (out = .normal true) (seed p le hook (i+1) ns)

theorem seeded (ok : Stores p le i values b t) (hook : Primitive S) (h : Objects.Heap S) :
    Trace (seed p le hook i values) (openBlock b h) () (openBlock t h) := by
  apply Flow.VM.execution_iff.mpr
  induction values generalizing i b with
  | nil =>
    rw [Stores] at ok
    cases ok
    exact .done
  | cons _ _ ih =>
    obtain ⟨u,one,more⟩ := ok
    exact Runs.bind_iff.mpr ⟨_,openBlock u h,Flow.VM.execution_iff.mp (one.2.2 hook h),
      require_iff.mpr ⟨rfl,ih more⟩⟩

end JsProof.Test262.ResizeExhausted
