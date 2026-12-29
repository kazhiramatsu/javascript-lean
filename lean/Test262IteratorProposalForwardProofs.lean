import Test262IteratorProposalForwardRun

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalForward
open Objects
open Values (Number)
open IteratorTrace (Memory data)
open IteratorProposalSteps (history)
open IteratorProposalClosing (Frame)
open IteratorProposalStream (Hooks Launched launched)
open GeneratorMeta (guarded)

def Exact (v : Nat) := ∀ i ≤ v, (Number.ofNat i).finiteUnits = some (false,i*2^1074)

def Measured (h : Memory) (c : Counts) :=
  (history h).count "get" = c.gets ∧ (history h).count "call" = c.calls ∧
    Exact c.gets ∧ Exact c.calls

theorem measured {h c} (ok : measures h c = true) : Measured h c := by
  obtain ⟨a,b,left,right⟩ := of_decide_eq_true ok
  have safe : ArraySearch.limit ≤ 2^53 := by decide
  exact ⟨a,b,fun _ le => Number.natural_exact (Nat.le_trans le (Nat.le_trans left safe)),
    fun _ le => Number.natural_exact (Nat.le_trans le (Nat.le_trans right safe))⟩

def Before (h : Memory) : Mode → Prop
  | .direct _ => True
  | .emptyLoop c _ => Measured h c

theorem observed {h m} (ok : beforeOK h m = true) : Before h m := by
  cases m with
  | direct => trivial
  | emptyLoop => exact measured ok

def Ran (ops : Hooks) (f : Frame) (t z : Memory) : Mode → Prop
  | .direct n => Requests ops n f t z
  | .emptyLoop _ after => Acquired t f ∧ Exhausted ops f t z ∧ Measured z after

theorem ran {ops f t z m} (ok : run ops f t m = some z) : Ran ops f t z m := by
  cases m with
  | direct => exact requested ok
  | emptyLoop =>
    rw [run] at ok
    obtain ⟨_,ready,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,done,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,counts,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨acquired (guarded ready),exhausted done,measured (guarded counts)⟩

def Verified (p : Program) :=
  ∃ xs i h f t z, Produced xs p.source ∧ Made (poisoned p.mode) i h ∧ Before h p.mode ∧
    Launched (hooks xs i) h i p.invocation.method false p.invocation.width f t ∧
    Ran (hooks xs i) f t z p.mode ∧ (data z).invalid = false ∧ (history z).count "return" = 0

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  cases done : execute p with
  | none => rw [check,done] at ok; cases ok
  | some u =>
    unfold execute at done
    obtain ⟨xs,src,done⟩ := Assign.bind_some_iff.mp done
    obtain ⟨⟨i,h⟩,madeAt,done⟩ := Assign.bind_some_iff.mp done
    obtain ⟨_,before,done⟩ := Assign.bind_some_iff.mp done
    obtain ⟨⟨f,t⟩,started,done⟩ := Assign.bind_some_iff.mp done
    obtain ⟨z,runAt,done⟩ := Assign.bind_some_iff.mp done
    obtain ⟨_,valid,_⟩ := Assign.bind_some_iff.mp done
    exact ⟨xs,i,h,f,t,z,produced src,made madeAt,observed (guarded before),launched started,
      ran runAt,of_decide_eq_true (guarded valid)⟩

end JsProof.Test262.IteratorProposalForward
