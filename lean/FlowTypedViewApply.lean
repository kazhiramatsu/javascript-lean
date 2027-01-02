import FlowTypedViewObserve
import FlowTypedCallbackWriteDefine
import FlowClassDescriptorDefine
import Test262TypedViewDefine

/-! Conversion reads each requested field before the indexed dispatch.
Keep arbitrary ordinary heaps and conversion hooks in the statement,
including for rejected indices where conversion is skipped. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks toDescriptor)
open TypedViewDefine (realm data Applied)
open TypedViewWrite (layout store)
open TypedIntrinsic (dispatch dispatches)
open TypedWriteComposition (define define_iff)
open TypedArrayWrite (Primitive orThrow)
variable {success : Bool} {hooks : Hooks Unit}

def Convert (e : Element) (v : Nat) (hooks : Hooks Unit) :=
  Trace (Flow.DescriptorEffect.descriptor hooks (dispatch hooks.call) 2 (.object 1))
    (realm e v) (.normal (data e v)) (realm e v)

theorem convert_iff : Convert e v hooks ↔
    toDescriptor hooks (realm e v) 2 (.object 1) = some (.normal (data e v),realm e v) :=
  Flow.Effect.Implements.trace (Flow.DescriptorEffect.descriptor_iff
    (hooks:=hooks) (dispatches hooks.call) 2 (.object 1))

def Changed (x : Slot) (r : Region) (e : Element) (le : Bool) (b : Block)
    (i v : Nat) (success : Bool) (c : Block) : Prop :=
  TypedArrayIndex.Classified (indexKey i) (.numeric (.ofNat i)) ∧
  (∀ hooks, Convert e v hooks) ∧
  (∀ (S : Type) (hook : Primitive S) (h : Objects.Heap S),
    Trace (define hook (layout x r e le) (indexKey i) (data e v))
      (store b h) (.normal success) (store c h)) ∧
  orThrow x.index (.normal success) =
    if success then .normal (.object x.index) else .typeError

theorem changed_iff : Changed x r e le b i v success c ↔ Applied x r e le b i v success c := by
  constructor
  · rintro ⟨tag,desc,step,result⟩
    exact ⟨tag,fun hooks => convert_iff.mp (desc hooks),
      fun {S} hook h => define_iff.mp (step S hook h),result⟩
  · intro ok
    exact ⟨ok.canonical,fun hook => convert_iff.mpr (ok.descriptor hook),
      fun _ hook h => define_iff.mpr (ok.step hook h),ok.result⟩

/-- This write projection contains only the current size and bytes.
The maximum is supplied by the caller, never by the indexed setter. -/
def preserve (b c : Block) : Block := {c with maximum:=b.maximum}

theorem preserve_iff :
    Changed x r e le b i v success (preserve b c) ↔ Changed x r e le b i v success c :=
  Iff.rfl

theorem same_limit {t : Buffer} (pre : IteratorResize.Image e le s b)
    (post : IteratorResize.Image e le t c) : preserve b c = c := by
  rw [preserve,pre.max,← post.max]

end JsProof.Test262.TypedViewComposition
