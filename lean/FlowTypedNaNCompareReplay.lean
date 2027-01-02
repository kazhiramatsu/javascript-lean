import FlowTypedNaNComparePath
import FlowSeries

/-! Extract a chronological VM run for any admissible policy.
The implementation can choose differently for the freshly allocated
control, the reused sample, each helper index, and each update. -/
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

structure Policy where
  choose : Nat → Bool → Objects.DataViews.History → Encoding
  legal : ∀ i side log, Admits Update.word log → Admits (choose i side log) log

def defaultPolicy : Policy := ⟨fun _ _ _ => Update.word,fun _ _ _ h => h⟩

structure Frame where
  index : Nat
  control : Objects.DataViews.History
  sample : Objects.DataViews.History

def execute (policy : Policy) (x : Frame) :=
  applyBoth x.index (policy.choose x.index false x.control)
    (policy.choose x.index true x.sample) x.control x.sample

def Recorded (policy : Policy) (m : Method) (e : Element) (f : Factory) (le : Bool)
    (i : Nat) (s t : Bytes) (xs : List Frame) :=
  i + xs.length = count ∧ xs.map Frame.index = List.range' i xs.length ∧
    (∀ x ∈ xs, Batch m e f le x.index x.control x.sample) ∧
    Trace (Flow.Series.compile (execute policy) xs) s () t

theorem recorded (policy : Policy) (path : Path m e f le i s) :
    ∃ xs t, Recorded policy m e f le i s t xs := by
  induction path with
  | stop eq =>
    exact ⟨[],_,eq,rfl,(fun _ h => nomatch h),Flow.VM.execution_iff.mpr .done⟩
  | @more i s c d _ _ batch _ _ ih =>
    let x : Frame := ⟨i,c,d⟩
    let cp := policy.choose i false c
    let sp := policy.choose i true d
    have run : Trace (execute policy x) s () (TypedNaNCompare.next s i cp sp c d) :=
      apply_iff.mpr rfl
    obtain ⟨xs,t,len,ids,good,tr⟩ := ih cp sp
      (policy.legal i false _ (defaults batch).1) (policy.legal i true _ (defaults batch).2) _ run
    refine ⟨x::xs,t,?_,?_,?_,Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
      ⟨_,Flow.VM.execution_iff.mp run,Flow.VM.execution_iff.mp tr⟩)⟩
    · rw [List.length_cons,Nat.add_succ]
      exact (Nat.succ_add _ _).symm.trans len
    · rw [List.map_cons,List.length_cons,List.range',ids]
    · intro y member
      cases member with
      | head => exact batch
      | tail _ rest => exact good y rest

theorem split {xs ys : List Frame} {policy : Policy}
    (ok : Recorded policy m e f le i s t (xs ++ ys)) :
    ∃ mid, Trace (Flow.Series.compile (execute policy) xs) s () mid ∧
      Trace (Flow.Series.compile (execute policy) ys) mid () t := by
  obtain ⟨mid,left,right⟩ := Flow.Series.append.mp (Flow.VM.execution_iff.mp ok.2.2.2)
  exact ⟨mid,Flow.VM.execution_iff.mpr left,Flow.VM.execution_iff.mpr right⟩

end JsProof.Test262.NaNFlow.Comparison
