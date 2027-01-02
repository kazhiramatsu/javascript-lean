import JModelIntlBrandReads
import FlowSeries

/-!
Each attempted call reads the callee before evaluating the receiver.
Allocate its arguments in the resulting heap even on a brand error.
Only the target TypeError discharges the expected exception.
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

def attempt (site : IntlBrand.Site) (years : Bool) (slots : Objects.Intl.Slots)
    (x : IntlBrand.Input) : Code (Heap Unit) Unit :=
  .read fun h =>
    insist (loads site h) <| insist (x.available site h) <|
    .write (x.evaluate h).2 <| .read fun mid =>
    .write (args years mid).2 <|
    insist (!Intl.initialized slots site.owner (x.evaluate h).1) (.done ())

theorem attempted :
    Runs machine (attempt site years slots x) s () t ↔
    Loaded site s ∧ x.Readable site s ∧
      Intl.Rejects slots site.owner (x.evaluate s).1 (args years (x.evaluate s).2).1 t ∧
      (args years (x.evaluate s).2).2 = t := by
  rw [attempt,Runs.read_iff,insisting,loaded,insisting,available,
    Runs.write_iff,Runs.read_iff,Runs.write_iff,insisting,Bool.not_eq_true',
    Runs.done_iff,and_iff_right rfl,Intl.rejects_iff]

variable {xs ys : List IntlBrand.Input}

theorem chain :
    Runs machine (Flow.Series.compile (attempt site years slots) xs) s () t ↔
    IntlBrand.Sequence site years slots xs s t := by
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun seq => by cases seq; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,head,tail⟩
      obtain ⟨a,b,c,rfl⟩ := attempted.mp head
      exact .step a b rfl rfl c (ih.mp tail)
    · intro ok
      cases ok with
      | step a b first second reject tail =>
        refine ⟨_,attempted.mpr ⟨a,b,?_,?_⟩,ih.mpr tail⟩
        · rw [first,second]; exact reject
        · rw [first,second]

theorem split :
    IntlBrand.Sequence site years slots (xs ++ ys) s t ↔
    ∃ mid, IntlBrand.Sequence site years slots xs s mid ∧
      IntlBrand.Sequence site years slots ys mid t := by
  rw [← chain,Flow.Series.append]
  exact exists_congr fun _ => and_congr chain chain

end JsProof.JSCert.Registered.InvalidReceiver
