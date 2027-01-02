import FlowTypedSortQueries
import ObjectTypedNatSchedule

/-! The callback's comparison result and the primitive table must
agree for every allowed schedule. This includes repeated pairs and any
caller-supplied fallback, with the entire fallback state unchanged. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.GradedSort
open Linear (Code machine effect)
open Objects.TypedArrays.Order (Allowed Query Access)
open Objects.TypedArrays.NatSort (Grade Agrees Scheduled Queries datum key)
abbrev Compare := Objects.Value → Objects.Value → Code Unit Int
abbrev Spec := Objects.Value → Objects.Value → Option Int
variable {compare : Compare} {cmp : Spec} {g : Grade} {big : Bool}
  {xs ys : List Nat} {qs : List Query} {answers : List Bool}

def Models (compare : Compare) (cmp : Spec) :=
  ∀ x y z, Runs machine (compare x y) () z () ↔ cmp x y = some z

def sample (compare : Compare) (q : Query) : Code Unit Bool :=
  (compare q.1 q.2).bind fun z => .done (decide (z ≤ 0))

theorem callbacks_iff (ok : Models compare cmp) :
    Runs machine (Events.compile (sample compare) qs) () answers () ↔
      Queries cmp qs answers := by
  induction qs generalizing answers with
  | nil =>
    cases answers with
    | nil => exact ⟨fun _ => trivial,fun _ => .done⟩
    | cons => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | cons q tail ih =>
    obtain ⟨x,y⟩ := q
    rw [Events.cons]
    constructor
    · rintro ⟨a,⟨⟩,rest,step,more,rfl⟩
      obtain ⟨z,⟨⟩,did,done⟩ := Runs.bind_iff.mp step
      cases done
      exact ⟨⟨z,(ok x y z).mp did,rfl⟩,ih.mp more⟩
    · cases answers with
      | nil => exact fun h => (nomatch h)
      | cons _ rest =>
        rintro ⟨⟨z,did,rfl⟩,more⟩
        exact ⟨_,(),rest,Runs.bind_iff.mpr ⟨z,(),(ok x y z).mpr did,.done⟩,ih.mpr more,rfl⟩

def Schedule (g : Grade) (compare : Compare) (big : Bool) (xs : List Nat) :=
  ∀ qs, Allowed (xs.map (datum big)) qs →
    ∃ answers,
      VM.Trace Linear.expansion (VM.start (Events.compile (sample compare) qs) ())
        (VM.start (.done answers) ()) ∧
      ∀ (S : Type) (user : Query → Code S Bool) (s : S),
        TypedSortQueries.Trace (key g) user qs s answers s

theorem schedule_iff (ok : Models compare cmp) :
    Schedule g compare big xs ↔ Scheduled g cmp big xs := by
  constructor
  · intro all queries allowed
    obtain ⟨log,calls,table⟩ := all queries allowed
    refine ⟨log,(callbacks_iff ok).mp (VM.execution_iff.mp calls),fun S fallback s => ?_⟩
    let user : Query → Code S Bool :=
      fun q => .action (fun t => fallback t q) "unsupported fallback"
    have exactUser : TypedSortQueries.Implements user fallback := fun _ _ => Linear.action _ _ _
    exact (TypedSortQueries.trace_iff exactUser).mp (table S user s)
  · intro all queries allowed
    obtain ⟨log,calls,table⟩ := all queries allowed
    refine ⟨log,VM.execution_iff.mpr ((callbacks_iff ok).mpr calls),fun S user s => ?_⟩
    have exactUser : TypedSortQueries.Implements user (fun h q => effect (user q) h) :=
      fun _ _ => rfl
    exact (TypedSortQueries.trace_iff exactUser).mpr (table S _ s)

end JsProof.Flow.GradedSort
