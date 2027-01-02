import JModelIntlBrandResolve
import JModelPipeline

/-!
The identifier path is checked in every live realm. Execute the fixed
input list against every compatible slot assignment. If a guarded
getter is absent, do not build a descriptor or enter its branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.InvalidReceiver
open Test262 Test262.IntlBrand Objects Objects.Iteration
open GeneratorMeta (key str V)
open Flow (Runs)
open Flow.Linear (Code machine insist insisting)
variable {site : IntlBrand.Site} {slots : Objects.Intl.Slots}
  {s t u : Heap Unit} {strict years : Bool} {self : V} {x : IntlBrand.Input}
  {p : IntlBrand.Program} {src : String}

def Skip (strict : Bool) (realm : Realm) (site : IntlBrand.Site) {S : Type} (h : Heap S) :=
  IntrinsicPlans.Trace (GetterMetadata.absent realm.holder realm.objectProto (key site.name))
    h () h ∧ GetterMetadata.Fixed strict {} (key "propdesc") .undef ∧
    IntlGetter.Form.ifGetter.enters .undef = false

theorem skip {S : Type} {realm : Realm} {h : Heap S} :
    Skip strict realm site h ↔
    IntrinsicOwn.getOwnDescriptor h realm.holder realm.objectProto (key site.name) =
      some (.normal .undef,h) ∧ IntlGetter.Constant strict {} (key "propdesc") .undef ∧
      IntlGetter.Form.ifGetter.enters .undef = false :=
  and_congr GetterMetadata.absent_iff (and_congr GetterMetadata.fixed Iff.rfl)

structure Evidence (strict : Bool) (p : IntlBrand.Program) : Prop where
  listed : p.site.Listed
  binding : ∀ (S : Type) (realm : Realm) (h : Heap S), Live realm p.site h →
    Lookup strict realm p.site h (prepare realm p.site h)
  actual : Lookup strict r p.site (initial p.site) (ready p.site)
  installed : Checks strict p.site p.body
  optional : ∀ (S : Type) (realm : Realm) (h : Heap S) o, p.site.guarded = true →
    h.node realm.holder = some o → o.own (key p.site.name) = none → Skip strict realm p.site h
  freshSymbol : ∀ w : Symbols.Constant, Symbols.firstFree ≠ w.id

theorem evidence : Evidence strict p ↔ IntlBrand.Verified strict p :=
  ⟨fun ok => ⟨ok.listed,fun S a b live => lookup.mp (ok.binding S a b live),
    lookup.mp ok.actual,checks.mp ok.installed,
    fun S a b o yes node miss => skip.mp (ok.optional S a b o yes node miss),ok.freshSymbol⟩,
   fun ok => ⟨ok.listed,fun S a b live => lookup.mpr (ok.binding S a b live),
    lookup.mpr ok.actual,checks.mpr ok.installed,
    fun S a b o yes node miss => skip.mpr (ok.optional S a b o yes node miss),ok.freshSymbol⟩⟩

theorem file {W Q R : Type} (machine : Flow.System W Q R) (s : W) :
    IntlBrand.Pass strict src ↔
    Accepted machine s IntlBrand.lexAll IntlBrand.parse strict src (Evidence strict) := by
  rw [accepted_iff,IntlBrand.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl evidence.symm)

end JsProof.JSCert.Registered.InvalidReceiver
