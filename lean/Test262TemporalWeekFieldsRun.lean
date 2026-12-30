import Test262TemporalWeekFieldsRead

/-!
For-of iteration over an array literal. Each step installs a fresh
receiver while preserving calendar slots of every previous object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

def text (id : Text) : V := .primitive (.text id)

def Support (h : Host) (names : List Text) : Prop :=
  ∀ id, id ∈ names → h.has id = true

/-- Each iteration uses the next array element and threads the updated
calendar store. The final iteration checks length again before exiting. -/
inductive Runs (h : Host) (strict : Bool) (r : Realm) (ap : ObjectId) (b : Body) (a n : Nat) :
    World S → CalendarSlots → Nat → List Text → World S → CalendarSlots → Prop where
  | done {w : World S} {ids : CalendarSlots} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Runs h strict r ap b a n w ids n [] w ids
  | more {w u t : World S} {ids last : CalendarSlots} {k i : Nat} {id : Text} {rest : List Text} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → k < n →
      Reads w.heap a (indexKey k) (text id) →
      Step h strict r ap b id w ids i u →
      Runs h strict r ap b a n u (attach ids i id) (k+1) rest t last →
      Runs h strict r ap b a n w ids k (id::rest) t last

variable {S : Type} {w t : World S} {ids last : CalendarSlots} {names : List Text}
  {strict : Bool} {h : Host} {r : Realm} {ap : ObjectId} {b : Body} {a n k : Nat}

theorem runs (strict : Bool) (ids : CalendarSlots) (ap : ObjectId) (live : Live r b.site w)
    (support : Support h names) (tests : names.all (checked b) = true)
    (items : Available w a n k (names.map text)) :
    ∃ t last, Runs h strict r ap b a n w ids k names t last ∧ w.extendsHeap t := by
  induction names generalizing w ids k with
  | nil =>
    have stop : k = n := items.1
    rw [stop]
    exact ⟨_,_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons id rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at tests
    obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
    obtain ⟨i,u,act,wu⟩ := step (support id (.head _)) strict live tests.1 ap ids
    obtain ⟨t,last,next,ut⟩ := ih (attach ids i id) (live.later wu)
      (fun y mem => support y (.tail _ mem)) tests.2 (items.next wu)
    have lt : k < n := by
      have size : k + ((rest.map text).length+1) = n := items.1
      rw [← size,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    exact ⟨_,_,.more len lt (get 0 (text id) rfl) act next,World.append wu ut⟩

theorem preserved (steps : Runs h strict r ap b a n w ids k names t last) :
    ∀ i o, w.heap.node i = some o → last i = ids i := by
  induction steps with
  | done => intro i o hit; rfl
  | more _ _ _ first _ ih =>
    intro j o hit
    obtain ⟨x,v,created⟩ := first.fresh
    have eq := created.frame j o hit
    rw [v.selected] at eq
    exact (ih j o (created.creation.2.2.2.2.2.2.2 j o hit).1).trans eq

theorem all_calendars (tests : names.all (checked b) = true) : Support CalendarId.all names := by
  induction names with
  | nil => intro _ mem; cases mem
  | cons id rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at tests
    intro y mem
    cases mem with
    | head =>
      obtain ⟨x,v⟩ := valid tests.1
      rw [← v.selected]
      exact represented v.loaded
    | tail _ inTail => exact ih tests.2 y inTail

end JsProof.Test262.TemporalWeekFields
