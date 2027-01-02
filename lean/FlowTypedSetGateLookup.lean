import FlowTypedTransferBatch
import FlowTypedArrayBrandDispatch
import FlowTypedCallbackInit
import Test262TypedSetGate

/-! Find the inherited set method on the concrete prototype. Check its
dispatch against the slot entry point for arbitrary argument lists.
The receiver remains the typed-array instance throughout the lookup. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGateComposition
open TypedSetGate
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetGate.Program} {k : Family} {c : Call}
  {f : Factory} {e : Element} {z : End State}
open TypedArrayFamily (projection address)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayBrandComposition (applied applied_eq)
open TypedArrayIndex (Sample Prepared)
variable {l : Layout} {cap : Capacity} {s : Sample}

def Linked (l : Layout) (cap : Capacity) : Prop :=
  let h := projection l.kind .prototype (.named "set")
  let key := TypedArrayProperties.propertyKey (.named "set")
  (∀ fn : Objects.Calls Unit,
    Trace (Flow.OrdinaryAccess.get (dispatch fn) (address .prototype l.kind) key target 2)
      h (.normal (.object method.id)) h) ∧
  ∀ args, effect (applied (.object method.id) target args) (l.store cap) =
    effect (TypedArrayBrandComposition.method target args .slot) (l.store cap)

theorem linked_iff : Linked l cap ↔ Lookup l cap := by
  unfold Linked Lookup
  dsimp only
  apply and_congr
  · apply forall_congr'
    intro fn
    rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (dispatches fn),Objects.get_iff]
  · apply forall_congr'
    intro args
    rw [applied_eq,TypedArrayBrandComposition.method_eq]
    cases TypedArrayBrands.call (l.store cap) (.object method.id) target args <;>
      cases TypedArrayBrands.enter (l.store cap) target args .slot <;>
      simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,and_true] <;>
      exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩

def Initialized (s : Sample) (e : Element) (f : Factory) :=
  ∀ le, ∃ mem, Trace (TypedFill.prepare s e f le) () mem ()

theorem initialized_iff : Initialized s e f ↔ ∀ le, ∃ mem, Prepared s e f le mem := by
  constructor
  · intro all le
    obtain ⟨mem,ok⟩ := all le
    exact ⟨mem,TypedFill.prepared ok⟩
  · intro all le
    obtain ⟨mem,ok⟩ := all le
    obtain ⟨v,run,_⟩ := TypedFill.realize ok
    exact ⟨v,run⟩

end JsProof.Test262.TypedSetGateComposition
