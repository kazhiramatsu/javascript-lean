import JModelCallbackEvent
import JModelArrayLockReport

/-!
Universal obligations for the factories, indices and descriptors can be
replayed by a forEach machine on every valid encoding. Position evidence
distinguishes repeated equal entries. A split of the list determines the
callback arguments and a trace of precisely that visit.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLockVM
open Objects
open Objects.ArrayCallback.Dense (request ops buffer events event)
variable {α S : Type} {xs : List α} {goal other : α → Prop}

structure Visits (xs : List α) (goal : α → Prop) : Prop where
  covers : ∀ x ∈ xs, goal x
  fits : xs.length ≤ Arrays.maxLength
  each : ∀ {S : Type} (h : Heap S) (call : Calls S) (fn i : ObjectId) (proto : Option ObjectId)
    (encode : α → Objects.Value) (succeeds : Objects.Value → Bool),
    h.node i = some (buffer proto (xs.map encode)) →
    (∀ x ∈ xs, goal x → succeeds (encode x) = true) →
    CallbackSegment.Whole (ops call fn succeeds) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 (xs.map encode)⟩

theorem visits_iff (same : ∀ x, goal x ↔ other x) :
    Visits xs goal ↔ Test262.ArrayLocked.Each.Complete xs other := by
  constructor
  · intro ok
    refine ⟨fun x mem => (same x).mp (ok.covers x mem),ok.fits,?_⟩
    intro S h call fn i proto encode succeeds ready transport
    exact CallbackSegment.whole_iff.mp (ok.each h call fn i proto encode succeeds ready
      (fun x mem good => transport x mem ((same x).mp good)))
  · intro ok
    refine ⟨fun x mem => (same x).mpr (ok.covered x mem),ok.bounded,?_⟩
    intro S h call fn i proto encode succeeds ready transport
    exact CallbackSegment.whole_iff.mpr (ok.trace h call fn i proto encode succeeds ready
      (fun x mem good => transport x mem ((same x).mpr good)))

theorem split_events (fn i n : ObjectId) (before after : List α) (x : α)
    (encode : α → Objects.Value) :
    events i fn n ((before ++ x :: after).map encode) =
      events i fn n (before.map encode) ++
        event i fn (n + before.length) (encode x) ::
          events i fn (n + before.length + 1) (after.map encode) := by
  induction before generalizing n with
  | nil => rfl
  | cons a tail ih =>
    rw [List.cons_append,List.map_cons,List.map_cons,events,events,List.cons_append,
      ih,List.length_cons,Nat.add_right_comm,Nat.add_assoc n tail.length 1]

theorem Visits.site (ok : Visits xs goal) {h : Heap S} (call : Calls S) (fn : ObjectId)
    {i proto} {encode : α → Objects.Value} {succeeds : Objects.Value → Bool}
    (ready : h.node i = some (buffer proto (xs.map encode)))
    (transport : ∀ x ∈ xs, goal x → succeeds (encode x) = true)
    {before after : List α} {x : α} (atRow : xs = before ++ x :: after) :
    goal x ∧ Nonempty (CallbackSegment.Site (ops call fn succeeds) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 (xs.map encode)⟩
      (events i fn 0 (before.map encode)) (event i fn before.length (encode x))
      (events i fn (before.length+1) (after.map encode))) := by
  subst xs
  have found : x ∈ before ++ x :: after := by
    clear ok ready transport
    induction before with
    | nil => exact .head _
    | cons _ _ ih => exact .tail _ ih
  have split := split_events fn i 0 before after x encode
  rw [Nat.zero_add] at split
  exact ⟨ok.covers x found,(ok.each h call fn i proto encode succeeds ready transport).at_event split⟩

end JsProof.JSCert.Registered.ArrayLockVM
