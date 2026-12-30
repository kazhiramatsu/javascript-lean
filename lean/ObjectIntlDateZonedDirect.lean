import ObjectIntlDateKindSlots

/-!
Temporal §§15.6.22 and 15.7. HandleDateTimeValue examines known Temporal families before ZonedDateTime. A range with two ZonedDateTimes clears the type-compatibility check and fails while handling its first endpoint. All other format behavior is a continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZoned
open Temporal (World Family carries)
open DateKind (convert Converted supported conflict)

variable {S A : Type} {w : World S} {i j : ObjectId} {x y : Int}
  {b : Slots} {id : ObjectId}

def earlier : List Family := [.date,.dateTime,.time,.yearMonth,.monthDay,.instant]
def unsupported (slots : Temporal.Slots) (x : Value) :=
  !(earlier.any (fun f => carries slots f x)) && carries slots .zonedDateTime x

def handle (slots : Temporal.Slots) (v : Value) (h : Heap S)
    (next : Value → Heap S → Option (Outcome S A)) :=
  if unsupported slots v then some (.typeError,h) else next v h

def one (slots : Temporal.Slots) (ops : Strings.Ops S) (v : Value) (h : Heap S)
    (next : Value → Heap S → Option (Outcome S A)) :=
  Outcome.after (convert slots ops h v) fun x t => handle slots x t next

def two (slots : Temporal.Slots) (next : DateKind.Next S A) : DateKind.Next S A :=
  fun x y h => handle slots x h fun a t => handle slots y t (next a)

theorem only (first : w.internal i = some (.zonedUTC x)) :
    unsupported w.slots (.object i) = true ∧ supported w.slots (.object i) = true := by
  unfold unsupported earlier supported DateKind.kinds
  dsimp only [List.any,carries,World.slots]
  rw [first]
  exact ⟨rfl,rfl⟩

theorem together (first : w.internal i = some (.zonedUTC x))
    (second : w.internal j = some (.zonedUTC y)) :
    conflict w.slots (.object i) (.object j) = false := by
  unfold conflict DateKind.same
  rw [(only first).2,(only second).2]
  unfold DateKind.kinds
  dsimp only [List.all,carries,World.slots]
  rw [first,second]
  rfl

theorem singleton (first : w.internal i = some (.zonedUTC x)) (ops : Strings.Ops S)
    (next : Value → Heap S → Option (Outcome S A)) :
    one w.slots ops (.object i) w.heap next = some (.typeError,w.heap) := by
  rw [one,DateKind.convert_iff.mpr (Converted.slot (only first).2)]
  change handle _ _ _ _ = _
  rw [handle,(only first).1]
  rfl

theorem range (valid : b id Service.dateTime.name = true) (ops : Strings.Ops S)
    (first : w.internal i = some (.zonedUTC x)) (second : w.internal j = some (.zonedUTC y))
    (next : DateKind.Next S A) :
    DateKind.run b w.slots ops w.heap (.object id) (.object i) (.object j)
      (two w.slots next) = some (.typeError,w.heap) := by
  rw [DateKind.evaluated valid rfl (.slot (only first).2) (.slot (only second).2),
    DateKind.finish,together first second,ite_eq_right (by decide : false ≠ true),
    two,handle,(only first).1]
  rfl

end JsProof.Objects.Intl.DateZoned
