import Test262StringPatternRows
import Test262RegExpArrayCheck

/-! The loop limit is read from the expected array at every guard,
including the final false one. Each body performs a new match and
a pair of independent indexed reads. The loop count is not extracted
from any RegExp result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternValues
open Objects
open StringScripts (World)
open StringPattern (Pattern)
open RegExpArray (guardAt)

abbrev length (a : Table) (h : World) :=
  read h a.id Assign.lengthKey = some (.primitive (.number (.ofNat a.size)))

def LengthRead (a : Table) (h : World) :=
  Read h a.id Assign.lengthKey (.primitive (.number (.ofNat a.size)))

def loop (f : Frame) (a : Table) (p : Pattern) : Nat → Nat → World → Option World
  | 0,i,h => do
    guard (decide (length a h) && !guardAt i a.size)
    return h
  | n+1,i,h => do
    guard (decide (length a h) && guardAt i a.size)
    let t ← compare f i h (indexRow p)
    loop f a p n (i+1) t

inductive Iterated (f : Frame) (a : Table) (p : Pattern) :
    Nat → World → World → Prop where
  | done : LengthRead a h → guardAt a.size a.size = false → Iterated f a p a.size h h
  | step : i < a.size → LengthRead a h → guardAt i a.size = true →
      Compared f i h (indexRow p) t → Iterated f a p (i+1) t u → Iterated f a p i h u

theorem iterated {a : Table} (bound : i+n = a.size) (ok : loop f a p n i h = some u) :
    Iterated f a p i h u := by
  induction n generalizing i h with
  | zero =>
    have eq : i = a.size := bound
    subst i
    rw [loop] at ok
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp ok
    have good := GeneratorMeta.guarded yes
    rw [Bool.and_eq_true] at good
    cases done
    refine .done (read_ok (of_decide_eq_true good.1)) ?_
    cases g : guardAt a.size a.size with
    | false => rfl
    | true => rw [g] at good;cases good.2
  | succ n ih =>
    rw [loop] at ok
    obtain ⟨_,yes,ok⟩ := Assign.bind_some_iff.mp ok
    have good := GeneratorMeta.guarded yes
    rw [Bool.and_eq_true] at good
    obtain ⟨t,step,rest⟩ := Assign.bind_some_iff.mp ok
    have less : i < a.size := by
      rw [← bound,Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    refine .step less (read_ok (of_decide_eq_true good.1)) good.2 (compared step)
      (ih ?_ rest)
    rw [Nat.succ_add,← Nat.add_succ];exact bound

inductive Operation where
  | one (r : Row)
  | each (pat : Pattern)
  deriving Lean.ToExpr

def step (f : Frame) (h : World) : Operation → Option World
  | .one r => compare f 0 h r
  | .each p => do
    let a ← f.table
    guard (decide (a.size ≤ 64))
    loop f a p a.size 0 h

inductive Step (f : Frame) (h : World) : Operation → World → Prop where
  | one : Compared f 0 h r t → Step f h (.one r) t
  | each : f.table = some a → a.size ≤ 64 → Iterated f a pat 0 h t → Step f h (.each pat) t

theorem stepped (ok : step f h op = some t) : Step f h op t := by
  cases op with
  | one => exact .one (compared ok)
  | each pat =>
    obtain ⟨a,table,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,cap,run⟩ := Assign.bind_some_iff.mp ok
    exact .each table (of_decide_eq_true (GeneratorMeta.guarded cap)) (iterated (Nat.zero_add _) run)

def run (f : Frame) : World → List Operation → Option World
  | h,[] => some h
  | h,op::rest => do run f (← step f h op) rest

inductive Runs (f : Frame) : World → List Operation → World → Prop where
  | done : Runs f h [] h
  | more : Step f h op t → Runs f t rest u → Runs f h (op::rest) u

theorem runs (ok : run f h p = some out) : Runs f h p out := by
  induction p generalizing h with
  | nil => cases ok;exact .done
  | cons op rest ih =>
    rw [run] at ok
    obtain ⟨t,one,done⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped one) (ih done)

end JsProof.Test262.StringPatternValues
