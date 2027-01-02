import FlowClassRegExpChangeSource
import FlowClassRegExpFlagsAccess

/-! Here the flag environment has no user callbacks. All successful reads
    therefore preserve the heap. Unknown getter identities still throw, and
    no claim is made about their post-throw state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

open RegExpFlags (Steps Executed Accessed)
variable {i : ObjectId} {q : Original} {h u : World}

def Stable {A : Type} (h : World) (out : Outcome State A) : Prop :=
  match out.1 with
  | .normal _ => out.2 = h
  | _ => True

theorem Stable.map {A B : Type} {out : Outcome State A} (stable : Stable h out) (f : A → B) :
    Stable h (out.map f) := by
  rcases out with ⟨(_|_|_),_⟩ <;> exact stable

theorem stable_descriptor (q : Original) (i h d) :
    Stable h (readDescriptor (StringFlags.getter (scope i q)) h (.object i) d) := by
  rcases d with _|(_|⟨_|fn,_,_,_⟩) <;> try exact Eq.refl _
  rw [readDescriptor]
  dsimp only [StringFlags.getter]
  cases StringFlags.builtin fn with
  | none => exact True.intro
  | some f =>
    dsimp only
    cases RegExpFlags.has prototype (StringFlags.original (scope i q)) f (.object i) <;>
      first | exact True.intro | exact Eq.refl _

theorem stable_get {v k fuel} (hit : Get (StringFlags.getter (scope i q)) h i k (.object i)
    fuel (.normal v,u)) : u = h := by
  have ran := Objects.get_iff.mp hit
  rw [Objects.get] at ran
  cases found : search h i k fuel <;> rw [found] at ran
  · cases ran
  · rename_i d
    have result := stable_descriptor q i h (d.map Found.descriptor)
    have same : readDescriptor (StringFlags.getter (scope i q)) h (.object i)
        (d.map Found.descriptor) = (.normal v,u) := Option.some.inj ran
    rw [same] at result
    exact result

theorem stable_steps {xs fuel out} (ran : Steps (StringFlags.getter (scope i q)) i fuel xs h out) :
    Stable h out := by
  induction ran with
  | done => exact Eq.refl _
  | error | raised => exact True.intro
  | next read _ ih =>
    cases stable_get read
    exact ih.map _

theorem stable_result {out fuel} (ran : Executed (StringFlags.getter (scope i q))
    fuel h (.object i) out) : Stable h out := by
  cases ran with
  | object steps => exact (stable_steps steps).map _

theorem stable_access {fn fuel k out}
    (ran : Accessed (StringFlags.getter (scope i q)) fn fuel h i k out) : Stable h out := by
  obtain ⟨_,_,observed⟩ := ran
  split at observed
  · exact stable_result observed
  rw [← Objects.read_iff.mp observed]
  exact stable_descriptor ..

end JsProof.Test262.RegExpRecompile.ChangeFlow
