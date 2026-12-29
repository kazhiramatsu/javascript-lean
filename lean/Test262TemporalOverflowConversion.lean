import Test262TemporalOverflowItems

/-!
Only a successful conversion of the first argument reaches the option
read. Field order is conditional on the operation. A duration copy or
negation allocates its own internal slots before the rejection.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflow
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input)
open TemporalTypes (Bag Access)
open TemporalDefault (Amount Slot Allocated)
open Values (Number Text)

variable {S : Type} {r : Realm} {w u v t : World S} {i j : ObjectId} {s : Site} {x : Text}

variable {e : Item} {y : Objects.Value}

def suitable (s : Site) (item : Item) : Bool :=
  if s.op = .fromString then factoryOK s.family item
  else match item with
  | .temporal x => callOK s (some x) .duration
  | .fields xs => callOK s none (.literal xs)
  | .text _ => false

inductive Converted (r : Realm) (s : Site) (w : World S) :
    Item → Objects.Value → World S → Prop where
  | instanceArg {input i : _} : s.op = .fromString →
      TemporalTypes.fromBranded s.family input.family = true →
      Slot r w i (some (.instanceOf input)) →
      Converted r s w (.temporal input) (.object i) w
  | iso {x v : _} : s.op = .fromString → TemporalTypes.calendarOrTime s.family = true →
      ISO.convert s.family x = some v →
      Converted r s w (.text x) (.primitive (.text x)) w
  | fields {xs i : _} :
      (s.op = .fromString ∨ s.op = .withFields) → Stored r xs i w →
      fieldsOK (decide (s.op = .withFields)) s.family xs = true →
      Access w i xs (TemporalTypes.order (decide (s.op = .withFields)) s.family) .proceed →
      Converted r s w (.fields xs) (.object i) w
  | duration {input i d t : _} : TemporalTypes.arithmetic s = true →
      TemporalDefault.Material (sub s) (.instanceOf input) d →
      TemporalDefault.Converted r w i (sub s) (.instanceOf input) d t →
      Converted r s w (.temporal input) (.object i) t
  | record {xs i t : _} : TemporalTypes.arithmetic s = true →
      TemporalTypes.ToDuration r w xs i (sub s) t →
      Converted r s w (.fields xs) (.object i) t

theorem access {update f xs} (stored : Stored r xs i w) (clean : Clean r w)
    (ok : fieldsOK update f xs = true) :
    Access w i xs (TemporalTypes.order update f) .proceed := by
  rw [fieldsOK,Bool.and_eq_true] at ok
  exact TemporalTypes.access stored clean (of_decide_eq_true ok.2)

private theorem some_iff {α : Type} {o : Option α} : o.isSome = true ↔ ∃ y, o = some y := by
  cases o with
  | none => exact ⟨fun no => (by cases no),fun ⟨_,no⟩ => by cases no⟩
  | some val => exact ⟨fun _ => ⟨val,rfl⟩,fun _ => rfl⟩

theorem convert (held : Held r w e y) (clean : Clean r w) (ok : suitable s e = true) :
    ∃ t, Converted r s w e y t ∧ w.extendsHeap t := by
  unfold suitable at ok
  split at ok
  · next factory =>
    cases held with
    | construct slot =>
      rw [factoryOK,Bool.and_eq_true] at ok
      exact ⟨_,.instanceArg factory ok.1 slot,World.unchanged _⟩
    | text =>
      rw [factoryOK,Bool.and_eq_true,some_iff] at ok
      obtain ⟨fam,_,eq⟩ := ok
      exact ⟨_,.iso factory fam eq,World.unchanged _⟩
    | record stored =>
      have scan := access stored clean ok
      have no : decide (s.op = .withFields) = false := by rw [factory]; rfl
      refine ⟨_,.fields (.inl factory) stored ?_ ?_,World.unchanged _⟩
      · rw [no]; exact ok
      · rw [no]; exact scan
  cases held with
  | text => cases ok
  | construct slot =>
    simp only [callOK,Bool.and_eq_true,some_iff] at ok
    obtain ⟨method,_,got⟩ := ok
    have mat := TemporalDefault.material got
    obtain ⟨_,step,ext⟩ := TemporalDefault.convert slot clean mat
    exact ⟨_,.duration method mat step,ext⟩
  | record stored =>
    simp only [callOK] at ok
    split at ok
    · next update =>
      have scan := access stored clean ok
      refine ⟨_,.fields (.inr update) stored ?_ ?_,World.unchanged _⟩
      · rw [decide_eq_true update]; exact ok
      · rw [decide_eq_true update]; exact scan
    rw [Bool.and_eq_true] at ok
    obtain ⟨_,step,ext⟩ := TemporalTypes.toDuration stored clean ok.2
    exact ⟨_,.record ok.1 step,ext⟩

end JsProof.Test262.TemporalOverflow
