import ObjectIntlDateCalendarCheck

/-!
Continue from SameTemporalType, allocate a RangeError at the first failed calendar, and preserve the updated heap. The calendar check is directional against the formatter, not equality between the two input calendars.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCalendar
open Temporal (Payload)
open Values (Text)

variable {S A : Type}

def State.error (s : State S) (proto : ObjectId) : State S :=
  ⟨s.world.push {prototype:=some proto} none,s.calendar⟩

abbrev Next (S A : Type) := Record → Record → Heap S → Option (Outcome S A)

def raise (proto : ObjectId) (h : Heap S) : Option (Outcome S A) :=
  some (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some proto}).2)

def consume (active : Text) (s : State S) (i : ObjectId) (proto : ObjectId)
    (h : Heap S) (k : Record → Option (Outcome S A)) : Option (Outcome S A) := do
  let payload ← s.world.internal i
  match ← handle active payload (s.calendar i) with
  | .error () => raise proto h
  | .ok record => k record

def prepare (active : Text) (s : State S) (proto : ObjectId) (k : Next S A) : DateKind.Next S A
  | .object i,.object j,h =>
    consume active s i proto h fun a => consume active s j proto h fun b => k a b h
  | _,_,_ => none

variable {s : State S} {i j id : ObjectId} {p q : Payload} {c d : Text} {proto : ObjectId}
    {brand : Slots} {active : Text}

theorem prepared (x : Live s i p c) (y : Live s j q d) (same : p.family = q.family)
    (plain : Plain p) (ready : brand id Service.dateTime.name = true)
    (ops : Strings.Ops S) (k : Next S A) :
    DateKind.run brand s.world.slots ops s.world.heap (.object id) (.object i) (.object j)
      (prepare active s proto k) =
    prepare active s proto k (.object i) (.object j) s.world.heap := by
  have eligible : p.family ≠ .duration := by
    cases plain with
    | inl h | inr h => rw [h];decide
  have other : q.family ≠ .duration := by rw [←same];exact eligible
  rw [DateKind.evaluated ready rfl (.slot (x.typed eligible)) (.slot (y.typed other)),
      DateKind.finish,homogeneous x y eligible same]
  rfl

theorem allowed (x : Live s i p c) (ok : handle active p c = some (.ok a))
    (h : Heap S) (k : Record → Option (Outcome S A)) : consume active s i proto h k = k a := by
  unfold consume
  rw [x.internal]
  dsimp only [Option.bind_eq_bind, Option.bind]
  rw [x.calendar,ok]

theorem denied (x : Live s i p c) (bad : handle active p c = some (.error ()))
    (h : Heap S) (k : Record → Option (Outcome S A)) :
    consume active s i proto h k = raise proto h := by
  unfold consume
  rw [x.internal]
  dsimp only [Option.bind_eq_bind, Option.bind]
  rw [x.calendar,bad]

structure CalendarError (s : State S) (i j id : ObjectId) (brand : Slots)
    (active : Text) (proto : ObjectId) : Prop where
  hit : ∀ (A : Type) (ops : Strings.Ops S) (k : Next S A),
    DateKind.run brand s.world.slots ops s.world.heap (.object id) (.object i) (.object j)
      (prepare active s proto k) =
      some (.throwValue (.object s.fresh),(s.error proto).world.heap)
  absent : s.world.heap.node s.fresh = none
  created : (s.error proto).world.heap.node s.fresh = some {prototype:=some proto}
  retained : s.world.extendsHeap (s.error proto).world

theorem incompatible (x : Live s i p iso) (y : Live s j q japanese)
    (same : p.family = q.family) (plain : Plain p) (ready : brand id Service.dateTime.name = true)
    (different : japanese ≠ active) : CalendarError s i j id brand active proto := by
  obtain ⟨absent,installed,_,frame⟩ := s.world.push_state {prototype:=some proto} none
  refine ⟨?_,absent,installed,frame⟩
  intro A ops k
  have second : Plain q := by unfold Plain;rw [←same];exact plain
  rw [prepared x y same plain ready,prepare,
    allowed x (accepted plain (.inl rfl)),denied y (rejected second (by decide) different)]
  rfl

theorem compatible (x : Live s i p iso) (y : Live s j q japanese)
    (same : p.family = q.family) (plain : Plain p) (ready : brand id Service.dateTime.name = true)
    (ops : Strings.Ops S) (k : Next S A) :
    DateKind.run brand s.world.slots ops s.world.heap (.object id) (.object i) (.object j)
      (prepare japanese s proto k) = k (result p) (result q) s.world.heap := by
  have second : Plain q := by unfold Plain;rw [←same];exact plain
  rw [prepared x y same plain ready,prepare,allowed x (accepted plain (.inl rfl)),
    allowed y (accepted second (.inr rfl))]

end JsProof.Objects.Intl.DateCalendar
