import FlowIntrinsicVerifyFrozen
import FlowPropertiesState
import Test262BuiltinProbe

/-!
Accessor verification reads only the descriptor. It neither retrieves
the property value nor invokes the getter. A successful deletion must
leave the holder reachable and the key absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BuiltinProbeComposition
open Objects BuiltinProbe
open PropertyComposition (Code Invocation seq seq_iff)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit} {call : Calls S}
  {i g : ObjectId} {k : Key} {p : Place} {h t u : Heap S} {o : Object}


def accessor (i : ObjectId) (k : Key) (g : ObjectId) : Code S :=
  seq (IntrinsicProbe.bridge.lift id (IntrinsicPlans.expect (IntrinsicPlans.descriptor i k)
    (.accessor (some g) none false true)))
    (seq (PropertyComposition.nonEnumerable i k)
      (seq (PropertyComposition.remove i k) (PropertyComposition.missing i k)))

def Removed (h : Heap S) (i : ObjectId) (k : Key) (g : ObjectId) (t : Heap S) :=
  ∃ original final, h.node i = some original ∧
    original.own k = some (.accessor (some g) none false true) ∧
    ¬ Properties.Enumerates h i k ∧ Properties.delete h i k = some (.normal true,t) ∧
    t.node i = some final ∧ final.own k = none

theorem accessor_iff : Runs sys (accessor i k g) h () t ↔ Removed h i k g t := by
  rw [accessor,seq_iff]
  constructor
  · rintro ⟨_,seen,rest⟩
    obtain ⟨⟨obj,node,own⟩,rfl⟩ := (IntrinsicPlans.Checks.slot _ _ _).mp
      (IntrinsicProbe.embed_iff.mp seen)
    obtain ⟨mid,hidden,rest⟩ := seq_iff.mp rest
    obtain ⟨_,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp hidden
    obtain ⟨_,gone,check⟩ := seq_iff.mp rest
    obtain ⟨⟨last,found,missing⟩,rfl⟩ := PropertyComposition.missing_iff.mp check
    obtain ⟨_,_,_,_,_,invisible,_⟩ := accessor_probe node own
    exact ⟨obj,last,node,own,invisible,PropertyComposition.remove_iff.mp gone,found,missing⟩
  · rintro ⟨obj,last,node,own,_,gone,found,missing⟩
    refine ⟨h,IntrinsicProbe.embed_iff.mpr ((IntrinsicPlans.Checks.slot _ _ _).mpr
      ⟨⟨obj,node,own⟩,rfl⟩),seq_iff.mpr ⟨h,?_,seq_iff.mpr
      ⟨_,PropertyComposition.remove_iff.mpr gone,
        PropertyComposition.missing_iff.mpr ⟨⟨last,found,missing⟩,rfl⟩⟩⟩⟩
    rw [PropertyComposition.nonEnumerable,Flow.ObjectEffect.inspect_iff,node,Option.bind_some,own]
    exact ⟨rfl,rfl⟩

theorem removes : (∃ t, Removed h i k g t) ↔ AccessorProbe h i k g := by
  constructor
  · rintro ⟨t,obj,last,ok⟩
    exact ⟨obj,t,last,ok⟩
  · rintro ⟨obj,t,last,ok⟩
    exact ⟨t,obj,last,ok⟩

end JsProof.Test262.BuiltinProbeComposition
