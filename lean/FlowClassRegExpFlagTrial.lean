import FlowClassRegExpFlagNative

/-! No baked-in equality between callee and expected constructors.
    A successful trial performs a foreign call and an identity comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagRealm.PairFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open RegexpFlagProperty.FlagFlow (Code equal equal_iff)
open PrimitiveHome (key)
open Flow.Linear (fetch Confirms expectTrue)

def brand (p : Pair) (a : Trial) : Code Unit :=
  fetch (owner (address a.callee .getter)) fun active =>
    expectTrue (decide (RegExpFlags.has (address active .proto) (fun _ => none)
      (p.atSide active) (.object (address a.receiver .proto)) = .typeError))

theorem brand_iff {p a h t} :
    Flow.Runs machine (brand p a) h () t ↔
      invoke p (address a.callee .getter) (.object (address a.receiver .proto)) =
        some .typeError ∧ h = t := by
  rw [brand,invoke,home]
  dsimp only [fetch,Option.bind_eq_bind,Option.bind_some,pure,Option.pure_def]
  rw [(Confirms.test _ _).run,decide_eq_true_eq,Option.some.injEq]
  exact and_congr_right fun _ => eq_comm

def attempt (p : Pair) (a : Trial) : Code Unit :=
  (equal (address a.expected .global) (key "TypeError") (.object (address a.expected .typeError))).bind
    fun _ => (brand p a).bind fun _ =>
      (createError a.callee).bind fun i => confirm i a.expected

theorem attempt_iff {p a h t} (std : Standard p h) :
    Flow.Runs machine (attempt p a) h () t ↔ Passed p h a t := by
  rw [attempt,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,next⟩
    obtain ⟨expected,rfl⟩ := equal_iff.mp read
    obtain ⟨_,_,call,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨raised,rfl⟩ := brand_iff.mp call
    obtain ⟨i,_,alloc,done⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨confirmed,rfl⟩ := confirm_iff.mp done
    exact ⟨expected,home _,raised,i,(create_iff std).mp alloc,confirmed⟩
  intro yes
  obtain ⟨i,alloc,read⟩ := yes.caught
  exact ⟨_,_,equal_iff.mpr ⟨yes.expected,rfl⟩,
    .bind (brand_iff.mpr ⟨yes.raised,rfl⟩)
      (.bind ((create_iff std).mpr alloc) (confirm_iff.mpr ⟨read,rfl⟩))⟩

theorem retained {p h a t} (yes : Passed p h a t) : Standard p t := by
  obtain ⟨_,alloc,_⟩ := yes.caught
  exact alloc.retained

end JsProof.Test262.RegexpFlagRealm.PairFlow
