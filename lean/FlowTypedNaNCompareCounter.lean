import FlowDataViewEvents
import FlowLinearGuard
import FlowLinearFetch
import Test262TypedNaNCompareLoop

/-! Both source counters use Number comparison and addition. The
natural index advances only after the Number result has been checked.
At zero fuel the final failed test must actually occur. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow.Comparison
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : Objects.DataViews.History} {a b : Witness} {s t : Bytes} {n i : Nat}
open TypedNaNCompare (Method control sample)
open TypedStaticStore (record layout)
open Objects.DataViews (Update)
open Objects.DataViews.Overlay (applyTo)
variable {m : Method} {c d : Objects.DataViews.History}
open Flow.Linear (fetch fetch_runs require require_iff)
open Flow (Runs)
open TypedNaNCompare (Counts)
variable {bound fuel : Nat}

def tick (bound : Nat) (body : Code Nat Unit) : Code Nat Unit :=
  .read fun i =>
    require (i < bound ∧ (Number.ofNat i).lt (.ofNat bound) = true) <|
      fetch (Compound.BinaryArithmetic.sum (.ofNat i) (.ofNat 1)) fun value =>
        require (value = .ofNat (i+1)) <| .write (i+1) body

def steps (bound : Nat) : Nat → Code Nat Unit
  | 0 => .read fun i => require (i = bound ∧ (Number.ofNat i).lt (.ofNat bound) = false) (.done ())
  | fuel+1 => tick bound (steps bound fuel)

theorem to_counts (run : Trace (steps bound fuel) i () bound) :
    Counts bound i ∧ bound = i+fuel := by
  rw [Trace,Flow.VM.execution_iff] at run
  induction fuel generalizing i with
  | zero =>
    obtain ⟨⟨rfl,last⟩,_⟩ := require_iff.mp (Runs.read_iff.mp run)
    exact ⟨.done rfl last,rfl⟩
  | succ fuel ih =>
    obtain ⟨⟨valid,less⟩,more⟩ := require_iff.mp (Runs.read_iff.mp run)
    obtain ⟨_,sum,ok⟩ := fetch_runs.mp more
    obtain ⟨eq,rest⟩ := require_iff.mp ok
    obtain ⟨path,len⟩ := ih (Runs.write_iff.mp rest)
    refine ⟨.go valid less (sum.trans (congrArg some eq)) path,?_⟩
    rw [Nat.add_succ]
    exact len.trans (Nat.succ_add i fuel)

def Counter (bound i : Nat) :=
  Trace (steps bound (bound - i)) i () bound

theorem counter_iff : Counter bound i ↔ Counts bound i := by
  constructor
  · exact fun ok => (to_counts ok).1
  · intro path
    induction path with
    | done eq stopped =>
      subst bound
      rw [Counter,Nat.sub_self]
      exact Flow.VM.execution_iff.mpr (.read (require_iff.mpr ⟨⟨rfl,stopped⟩,.done⟩))
    | @go i valid less sum _ ih =>
      have len : bound-i = (bound-(i+1))+1 := by
        rw [← Nat.sub_sub,Nat.sub_add_cancel (Nat.sub_pos_of_lt valid)]
      rw [Counter,len]
      exact Flow.VM.execution_iff.mpr (.read (require_iff.mpr ⟨⟨valid,less⟩,
        fetch_runs.mpr ⟨_,sum,require_iff.mpr
          ⟨rfl,.write (Flow.VM.execution_iff.mp ih)⟩⟩⟩))

end JsProof.Test262.NaNFlow.Comparison
