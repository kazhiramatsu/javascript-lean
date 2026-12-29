import ObjectProxyInvoke
import ObjectDenseApply
import ObjectReflectConstruct

/-!
Reduce Reflect.apply and Reflect.construct on newly allocated dense
argument arrays. The evidence includes length and each indexed Get.
Neither method can shortcut a missing element or getter through these
lemmas. The owning proxy and a distinct newTarget are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

open ArrayCallback.Dense (base)
variable {m : Machine S} {eligible : Enabled S}
  {i n id proto fuel : Nat} {h : Heap S} {args : List Value}

theorem reflectApply (getters : Calls S) (self : Value)
    (on : eligible h i = true)
    (site : h.node id = some (listObject proto args))
    (small : args.length ≤ Arrays.maxLength) :
    FunctionDispatch.run eligible (FunctionDispatch.Effects.provide (base getters) args.length)
      (call m fuel) h self (.apply (.object id)) (.object i) = call m fuel h i self args :=
  FunctionDispatch.DenseApply.forwarded getters _ _ on site small

theorem reflectConstruct (getters : Calls S)
    (on : eligible h i = true) (valid : eligible h n = true)
    (site : h.node id = some (listObject proto args))
    (small : args.length ≤ Arrays.maxLength) :
    Reflection.Construct.run eligible (base getters) args.length (construct m fuel) h
        (.object i) (.object id) (some (.object n)) =
      (construct m fuel h i args n).map (Outcome.map Value.object) := by
  have both : Reflection.Construct.select eligible h (.object i) (some (.object n)) =
      some (i,n) := by
    simp only [Reflection.Construct.select,on]
    change (do guard (eligible h n = true); some (i,n)) = _
    rw [valid]
    rfl
  exact Reflection.Construct.collected both (FunctionDispatch.DenseApply.collected getters site small) _

end JsProof.Objects.Proxies.Forward
