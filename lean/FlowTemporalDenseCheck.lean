import FlowTemporalDenseDuration
import FlowTemporalDeltaDispatch

/-!
Read names, resolve built-in paths, and check every duration helper
argument through the same traces as ordinary Temporal scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

open TopLevel (Env)
open TemporalConstruct (Literal)
variable {e : Env} {strict : Bool} {target : TemporalBuiltin.Target} {k : Key}
  {rest : Program S} {d : Duration} {xs : List Literal}

def see (strict : Bool) (e : Env) (k : Key) (v : V) (rest : Program S) : Program S :=
  before (fun _ _ => Flow.Counter.Trace (Flow.Counter.see strict k v) e () e) rest

theorem see_iff :
    Pass (see strict e k v rest) w a t b ↔
      e.read (.script strict) k = some v ∧ Pass rest w a t b := by
  rw [see,before_iff,Flow.Counter.see_iff,and_iff_left rfl]

def resolve (strict : Bool) (root i : ObjectId) (target : TemporalBuiltin.Target)
    (rest : Program S) : Program S :=
  seq (expect (TemporalWorld.path strict {} root i target) ()) rest

theorem resolve_iff :
    Pass (resolve strict j i target rest) w a t b ↔
      TemporalBuiltin.Resolved strict w.heap j i target ∧ Pass rest w a t b := by
  rw [resolve,seq_iff]
  constructor
  · rintro ⟨m,l,read,next⟩
    obtain ⟨probe,rfl⟩ := expect_iff.mp read
    obtain ⟨ok,rfl⟩ := TemporalWorld.path_iff.mp probe
    exact ⟨ok,next⟩
  · rintro ⟨ok,next⟩
    exact ⟨_,_,expect_iff.mpr ⟨TemporalWorld.path_iff.mpr ⟨ok,rfl⟩,rfl⟩,next⟩

def compare (x : Program S) (d : Duration) (xs : List Literal) : Program S :=
  seq x (expect (TemporalDeltaComposition.assertDuration d xs) ())

theorem compare_iff :
    Pass (compare rest d xs) w a t b ↔
      Pass rest w a t b ∧ TemporalHelpers.Matches (.duration d) .duration xs := by
  rw [compare,seq_iff]
  constructor
  · rintro ⟨m,l,ran,last⟩
    obtain ⟨helper,rfl⟩ := expect_iff.mp last
    obtain ⟨ok,rfl⟩ := TemporalDeltaComposition.helper_iff.mp helper
    exact ⟨ran,ok⟩
  · rintro ⟨ran,ok⟩
    exact ⟨_,_,ran,expect_iff.mpr ⟨TemporalDeltaComposition.helper_iff.mpr ⟨ok,rfl⟩,rfl⟩⟩

end JsProof.Test262.TemporalDense
