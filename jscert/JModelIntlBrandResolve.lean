import JModelIntlBrandLoop
import JModelIntlGetterFile

/-!
Resolve Intl, the constructor prototype and the method in order.
A property descriptor is allocated only in the accessor form. The
getter value is then read from the new descriptor in the enlarged heap.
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

open IntrinsicPlans (Trace equal seq)
open GetterMetadata (Fixed fixed absent_iff)
variable {S : Type} {h q : Heap S} {realm : Realm}

def path (realm : Realm) (site : IntlBrand.Site) : IntrinsicPlans.Code S Unit :=
  seq (equal realm.root (key site.owner) (.object realm.ctor))
    (equal realm.ctor (key "prototype") (.object realm.holder))

theorem reading {i : ObjectId} {k : Key} {v : V} :
    Trace (equal i k v) h () h ↔ IntrinsicOwn.Reads h i k v := by
  rw [IntrinsicPlans.trace_iff,IntrinsicPlans.equal_iff,and_iff_left rfl]

theorem reached :
    Trace (path realm site) h () h ↔
    IntrinsicOwn.Reads h realm.root (key site.owner) (.object realm.ctor) ∧
    IntrinsicOwn.Reads h realm.ctor (key "prototype") (.object realm.holder) := by
  rw [IntrinsicPlans.trace_iff,path,IntrinsicPlans.seq_iff]
  constructor
  · rintro ⟨_,one,two⟩
    obtain ⟨read,rfl⟩ := IntrinsicPlans.equal_iff.mp one
    exact ⟨read,(IntrinsicPlans.equal_iff.mp two).1⟩
  · rintro ⟨a,b⟩
    exact ⟨_,IntrinsicPlans.equal_iff.mpr ⟨a,rfl⟩,IntrinsicPlans.equal_iff.mpr ⟨b,rfl⟩⟩

def Binding (strict : Bool) (realm : Realm) (site : IntlBrand.Site) (h q : Heap S) : Prop :=
  if site.getter then
    ∃ j, Trace (IntrinsicPlans.snapshot realm.holder realm.objectProto (key site.name)) h j q ∧
      IntrinsicOwn.Fresh h q realm.objectProto j (TemporalGetter.field realm.function) ∧
      Fixed strict {} (key "propdesc") (.object j) ∧
      IntlGetter.Form.ifGetter.enters (.object j) = true ∧
      Trace (equal j IntrinsicOwn.Part.getter.key (.object realm.function)) q () q
  else
    Trace (equal realm.holder (key site.name) (.object realm.function)) h () h ∧
    Fixed strict {} (key site.name) (.object realm.function) ∧ q = h

theorem binding : Binding strict realm site h q ↔ Capture strict realm site h q := by
  rw [Binding,Capture]; cases value : site.getter with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact exists_congr fun _ => and_congr
      (IntrinsicPlans.trace_iff.trans IntrinsicPlans.snapshot_iff)
      (and_congr Iff.rfl (and_congr fixed (and_congr Iff.rfl reading)))
  | false => exact and_congr reading (and_congr fixed Iff.rfl)

def Lookup (strict : Bool) (realm : Realm) (site : IntlBrand.Site) (h q : Heap S) :=
  Trace (path realm site) h () h ∧ Binding strict realm site h q ∧
    IntrinsicType.typeOf realm.calls (.object realm.function) = str "function"

theorem lookup : Lookup strict realm site h q ↔ Resolved strict realm site h q := by
  rw [Lookup,Resolved,reached,binding,and_assoc]

end JsProof.JSCert.Registered.InvalidReceiver
