import FlowTypedViewCommit
import FlowClassDescriptorCollect
import Test262TypedDefineSeriesRun

/-! Stage a single descriptor directly or install it in an ordinary
bag and collect all enumerable entries. The bag passed to collection
is the actual successor of the ordinary set, for arbitrary call hooks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineSeriesComposition
open TypedViewPlan TypedViewComposition TypedDefineSeries
open IteratorResize (Buffer Region Image)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {le : Bool} {b c : Block} {i v n : Nat} {s t : Buffer}
  {ctx : Context} {p : TypedDefineSeries.Program} {x : Slot} {r : Region}
open Objects.Properties (Hooks)
open TypedViewEntries (bag entry plain Input)
open TypedViewDefine (data realm)
open TypedIntrinsic (dispatch dispatches)
variable {many : Bool}

def prepare (e : Element) (i v : Nat) (many : Bool) (hooks : Hooks Unit) :
    Code (Objects.Heap Unit) Unit :=
  let fire := dispatch hooks.call
  if many then
    (assertResult (Flow.OrdinaryAccess.set fire 2 (indexKey i) (.object 1) (.object 2) 2)
      (.normal true)).bind fun _ =>
      .read fun h => match h.node 2 with
        | none => .blocked "descriptor bag missing"
        | some bag => assertResult
            (Flow.DescriptorEffect.collect hooks fire 2 2 bag.ownKeys)
            (.normal [(indexKey i,data e v)])
  else
    assertResult (Flow.DescriptorEffect.descriptor hooks fire 2 (.object 1)) (.normal (data e v))

def initial (e : Element) (v : Nat) (many : Bool) :=
  if many then bag e v plain else realm e v

def finalHeap (e : Element) (i v : Nat) (many : Bool) :=
  if many then bag e v (entry (indexKey i)) else realm e v

def Prepared (e : Element) (i v : Nat) (many : Bool) : Prop :=
  ∀ hooks, Trace (prepare e i v many hooks)
    (initial e v many) () (finalHeap e i v many)

theorem prepared_iff : Prepared e i v many ↔ Input e i v many := by
  cases many with
  | false =>
    constructor
    · intro ok
      exact .direct fun hooks => convert_iff.mp (assert_iff.mp (ok hooks))
    · intro ok hooks
      cases ok with
      | direct fields => exact assert_iff.mpr (convert_iff.mpr (fields hooks))
  | true =>
    have install (call : Objects.Calls Unit) :
        Trace (Flow.OrdinaryAccess.set (dispatch call) 2 (indexKey i) (.object 1) (.object 2) 2)
          (bag e v plain) (.normal true) (bag e v (entry (indexKey i))) :=
      (Flow.Effect.Implements.trace (Flow.OrdinaryAccess.set_iff
        (dispatches call) 2 (indexKey i) (.object 1) (.object 2) 2)).mpr
        (Objects.set_iff.mp (TypedViewEntries.installed _ _ _ call))
    have collect (hooks : Hooks Unit) := Flow.Effect.Implements.trace
      (Flow.DescriptorEffect.collect_iff (hooks:=hooks) (dispatches hooks.call)
        2 2 (entry (indexKey i)).ownKeys)
      (s:=bag e v (entry (indexKey i)))
      (a:=.normal [(indexKey i,data e v)]) (t:=bag e v (entry (indexKey i)))
    constructor
    · intro ok
      refine .many (TypedViewEntries.installed _ _ _) ?_
      intro hooks
      obtain ⟨⟨⟩,mid,firstStep,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp (ok hooks))
      have reached := Flow.Linear.trace_iff.mp (install hooks.call)
      have actual := Flow.Linear.trace_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr firstStep))
      have eq := congrArg Prod.snd (Option.some.inj (actual.symm.trans reached))
      change mid = bag e v (entry (indexKey i)) at eq
      subst mid
      exact Objects.Properties.collect_iff.mp ((collect hooks).mp
        (assert_iff.mp (Flow.VM.execution_iff.mpr (Runs.read_iff.mp last))))
    · intro ok hooks
      cases ok with
      | many placed gathered =>
        exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨(),_,
          Flow.VM.execution_iff.mp (assert_iff.mpr (install hooks.call)),
          .read (Flow.VM.execution_iff.mp (assert_iff.mpr
            ((collect hooks).mpr (Objects.Properties.collect_iff.mpr (gathered hooks)))))⟩)

end JsProof.Test262.TypedDefineSeriesComposition
