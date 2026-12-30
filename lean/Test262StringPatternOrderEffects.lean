import ObjectStringReplacePath

/-! An object pattern takes the same protocol branch before and after
TC39 #3009. The fallback propagates the first failed conversion and
its heap, with no calls to a functional replacement. The claims hold
for arbitrary conversion operations, receivers and values. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringPatternOrder
open Objects
open Strings.Replacement (Request dispatch Dispatched fallback fallback_iff)
open Values (Text)

variable {S : Type} {ops : Strings.Ops S} {lib : Strings.Protocol.Ops S}
  {r : Request} {h u t : Heap S}

theorem object_pattern (lib : Strings.Protocol.Ops S) (h : Heap S) (v y : Objects.Value)
    (i : ObjectId) :
    dispatch .es2025 lib ⟨.once,v,.object i,y⟩ h =
      dispatch .tc39_3009 lib ⟨.once,v,.object i,y⟩ h := rfl

theorem both (ok : dispatch .tc39_3009 lib ⟨.once,v,.object i,y⟩ h = some out) :
    ∀ ed, Dispatched ed lib ⟨.once,v,.object i,y⟩ h out := by
  intro ed
  apply Strings.Replacement.dispatch_iff.mp
  cases ed <;> exact ok

theorem receiver_failure (fail :
    Strings.Coerced ops h r.receiver .string ops.codec.asText (.throwValue e,t)) :
    fallback ops r h = some ⟨.throwValue e,t,[]⟩ :=
  fallback_iff.mpr (.thrown fail)

theorem search_failure (recv :
    Strings.Coerced ops h r.receiver .string ops.codec.asText (.normal s,u))
    (fail : Strings.Coerced ops u r.pattern .string ops.codec.asText (.throwValue e,t)) :
    fallback ops r h = some ⟨.throwValue e,t,[]⟩ :=
  fallback_iff.mpr (.value recv (.thrown fail))

theorem replacement_failure (recv :
    Strings.Coerced ops h r.receiver .string ops.codec.asText (.normal s,u))
    (search : Strings.Coerced ops u r.pattern .string ops.codec.asText (.normal q,w))
    (noncallable : ops.conversion.callable w r.replacement = false)
    (fail : Strings.Coerced ops w r.replacement .string ops.codec.asText (.throwValue e,t)) :
    fallback ops r h = some ⟨.throwValue e,t,[]⟩ := by
  refine fallback_iff.mpr (.value recv (.value search ?_))
  rw [Strings.Replacement.Selected,noncallable]
  exact .thrown fail

end JsProof.Test262.StringPatternOrder
