import Test262TypedChangeLength
import FlowTypedSetStoreHistory
import FlowTypedSetSlotsGetter

/-! Read each newly installed getter with no arguments and the original
receiver. Each invocation receives the accumulated log without resetting it. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLengthComposition
open TypedChangeLength
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element)
open GeneratorMeta (num)
open Flow.Linear (Code)
variable {e : Element} {f : Factory} {le : Bool}
  {n k : Nat} {r : TypedChange.Row} {op : TypedChange.Action}
open Objects.Assign (lengthKey)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedSetSlotsComposition (put put_iff)
variable {t u : TypedChangeLength.Trace} {i : Nat}

def heap (n : Nat) (t : TypedChangeLength.Trace) := {state n with extra:=t}

def step (k : Nat) := assertResult (TypedIntrinsic.read (accessor k) 0 lengthKey 3)
  (.normal (num k))

theorem step_iff {v : Objects.Heap TypedChangeLength.Trace} :
    DataViewFlow.Trace (step k) (heap n t) () v ↔
      v = heap n (t ++ [(token n,.object 0,[])]) := by
  rw [step,assert_iff]
  constructor
  · intro ran
    have got := Objects.get_iff.mp (TypedIntrinsic.trace_iff.mp ran)
    change some (Objects.Completion.normal (num k),heap n (t ++ [(token n,.object 0,[])])) =
      some (Objects.Completion.normal (num k),v) at got
    exact (Prod.mk.inj (Option.some.inj got)).2.symm
  · rintro rfl
    exact TypedIntrinsic.trace_iff.mpr (Objects.get_iff.mpr rfl)

def reads (k : Nat) : Nat → Code (Objects.Heap TypedChangeLength.Trace) Unit
  | 0 => .done ()
  | j+1 => (step k).bind fun _ => reads k j

theorem reads_iff :
    DataViewFlow.Trace (reads k i) (heap n t) () (heap n u) ↔ Reads n k i t u := by
  induction i generalizing t with
  | zero =>
    constructor
    · intro ran
      have eq := (Flow.Runs.done_iff.mp (Flow.VM.execution_iff.mp ran)).2
      have same : t = u := congrArg Objects.Heap.extra eq
      cases same
      exact .done
    · intro ok; cases ok; exact Flow.VM.execution_iff.mpr .done
  | succ j ih =>
    rw [reads,DataViewFlow.Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,v,act,rest⟩
      obtain rfl := step_iff.mp (Flow.VM.execution_iff.mpr act)
      exact .next (Objects.get_iff.mpr rfl) rfl (ih.mp (Flow.VM.execution_iff.mpr rest))
    · intro ok
      cases ok with
      | next get _ tail =>
        exact ⟨(),_,Flow.VM.execution_iff.mp (assert_iff.mpr (TypedIntrinsic.trace_iff.mpr get)),
          Flow.VM.execution_iff.mp (ih.mpr tail)⟩

def Replaced (op : TypedChange.Action) (n k : Nat) :=
  token n < token (n+1) ∧
  DataViewFlow.Trace (put lengthKey (fields (n+1))) (shared n) () (shared (n+1)) ∧
  Preserves op (shared n) (shared (n+1)) ∧
  DataViewFlow.Trace (step k) (state (n+1)) ()
    (heap (n+1) [(token (n+1),.object 0,[])])

theorem replaced_iff : Replaced op n k ↔ Redefined op n k := by
  rw [Replaced,put_iff,step,assert_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,TypedIntrinsic.trace_iff.mp d⟩,
    fun ok => ⟨ok.fresh,ok.permitted,ok.frame,TypedIntrinsic.trace_iff.mpr ok.probe⟩⟩

end JsProof.Test262.TypedChangeLengthComposition
