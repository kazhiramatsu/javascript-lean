import FlowTypedSetGateLookup
import FlowTypedCtorNewData
import Test262TypedRangeRealm

/-! One concrete Get for the helper walk and the full dispatch
condition for arbitrary calls, access hooks and backing capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeComposition
open TypedRange
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)

open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedArrayFamily (projection address)
open TypedArrayBrands (Entry)
open TypedArrayStates (target Layout)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayBrandComposition (applied applied_eq)
open TypedCtorNewComposition (executeAt executeAt_iff)
variable {l : Layout} {cap : Capacity} {name : String} {m : Entry}

def read (e : Element) (name : String) (fn : Objects.Calls Unit) :=
  Flow.OrdinaryAccess.get (dispatch fn) (address .prototype e)
    (TypedArrayProperties.propertyKey (.named name)) target 2

def member (name : String) (m : Entry) (e : Element) : Code Unit Unit :=
  let h := projection e .prototype (.named name)
  executeAt (read e name (fun _ _ _ mem => (.typeError,mem))) h (.normal (.object m.id)) h

def Linked (name : String) (m : Entry) (l : Layout) (cap : Capacity) :=
  let h := projection l.kind .prototype (.named name)
  (∀ fn, Trace (read l.kind name fn) h (.normal (.object m.id)) h) ∧
  ∀ args, effect (applied (.object m.id) target args) (l.store cap) =
    effect (TypedArrayBrandComposition.method target args .validate) (l.store cap)

theorem linked_iff : Linked name m l cap ↔ Lookup name m l cap := by
  unfold Linked Lookup
  dsimp only
  apply and_congr
  · apply forall_congr'
    intro fn
    rw [read,Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (dispatches fn),Objects.get_iff]
  · apply forall_congr'
    intro args
    rw [applied_eq,TypedArrayBrandComposition.method_eq]
    cases TypedArrayBrands.call (l.store cap) (.object m.id) target args <;>
      cases TypedArrayBrands.enter (l.store cap) target args .validate <;>
      simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,and_true] <;>
      exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩

theorem member_iff :
    (Trace (member name m l.kind) () () () ∧ Linked name m l cap) ↔ Lookup name m l cap := by
  constructor
  · exact fun ok => linked_iff.mp ok.2
  · intro ok
    have all := linked_iff.mpr ok
    exact ⟨executeAt_iff.mpr (all.1 _),all⟩

end JsProof.Test262.TypedRangeComposition
