import JModelIntlBrandCall
import JModelIntlGetterBinding
import FlowClassIndexedLoop

/-!
Loop bodies see the post-next heap and let the array iterator finish
only once. The two bindings are initialized in separate lexical scopes.
A trace derives both the individual rejection witnesses and exhaustion.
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

open GetterMetadata (Fixed fixed)
open Indexed (World)

def body (site : IntlBrand.Site) (slots : Objects.Intl.Slots) : Flow.IndexedLoop.Body Unit :=
  fun receiver => .read fun h =>
    insist (loads site h && !Intl.initialized slots site.owner receiver) (.done ())

theorem models : Flow.IndexedLoop.Models (body site slots) (action site slots) := by
  intro v h t
  rw [body,Runs.read_iff,insisting,Runs.done_iff,and_iff_right rfl,action]
  cases ok : loads site h && !Intl.initialized slots site.owner v with
  | false => exact ⟨(fun ⟨eq,_⟩ => nomatch eq),fun eq => nomatch eq⟩
  | true => exact ⟨fun ⟨_,eq⟩ => congrArg some eq,fun eq => ⟨rfl,Option.some.inj eq⟩⟩

structure Loop (strict : Bool) (site : IntlBrand.Site) (slots : Objects.Intl.Slots)
    (z : World Unit) : Prop where
  installed : Installed site
  array : Fixed strict {} (key "invalidValues") (.object (first site))
  localValue : ∀ x ∈ cells site, Fixed strict {} (key "invalidValue") x
  trace : Flow.IndexedLoop.Trace layout (body site slots) (cells site) (start site) z

theorem iterates {z : World Unit} : Loop strict site slots z ↔ Iterated strict site slots z := by
  constructor
  · intro ok
    have walk := (Flow.IndexedLoop.walk_iff models).mp (Flow.VM.execution_iff.mp ok.trace)
    exact ⟨ok.installed,fixed.mp ok.array,fun x included => fixed.mp (ok.localValue x included),
      walk,attempts walk,Flow.IndexedLoop.exhausted ok.trace,fun _ other => walk.unique other⟩
  · intro ok
    exact ⟨ok.setup,fixed.mpr ok.binding,fun x included => fixed.mpr (ok.perStep x included),
      Flow.VM.execution_iff.mpr ((Flow.IndexedLoop.walk_iff models).mpr ok.walk)⟩

def Checks (strict : Bool) (site : IntlBrand.Site) : IntlBrand.Body → Prop
  | .calls years =>
    ∃ t, ∀ slots, Compatible site slots →
      Runs machine (Flow.Series.compile (attempt site years slots) inputs) (ready site) () t
  | .iteration => ∃ z, ∀ slots, Compatible site slots → Loop strict site slots z

theorem checks {b : IntlBrand.Body} : Checks strict site b ↔ Execution strict site b := by
  cases b with
  | calls => rw [Checks,Execution]; exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => chain
  | iteration => rw [Checks,Execution]; exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => iterates

end JsProof.JSCert.Registered.InvalidReceiver
