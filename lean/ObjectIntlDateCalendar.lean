import ObjectTemporalStrings
import ObjectTemporalCalendarId
import ObjectIntlOptions

/-!
Temporal §§3.3.24 and 5.3.27, withCalendar after ISO string construction. Keep the ISO payload and the independent [[Calendar]] slot. The ISO projection does not stand for a conversion to a Japanese era or calendar date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCalendar
open Temporal (Payload Family World)
open Temporal.CalendarId (Host)
open Temporal.ISO (Reading)
open Values (Text)
open Options (ascii)

def iso := Temporal.ISO.isoId
def japanese := ascii "japanese"
def gregory := ascii "gregory"

structure State (S : Type) where
  world : World S
  calendar : ObjectId → Text

variable {S : Type} {s u : State S} {i j : ObjectId} {p q : Payload}
  {c k : Text} {proto : Family → ObjectId}

def State.fresh (s : State S) := s.world.heap.nodes.length

def State.put (s : State S) (proto : Family → ObjectId) (p : Payload) (c : Text) : State S where
  world := s.world.push {prototype:=some (proto p.family)} (some p)
  calendar id := if id = s.fresh then c else s.calendar id

structure Live (s : State S) (i : ObjectId) (p : Payload) (c : Text) : Prop where
  present : ∃ obj, s.world.heap.node i = some obj
  internal : s.world.internal i = some p
  calendar : s.calendar i = c
  valid : p.valid = true

structure Born (s : State S) (proto : Family → ObjectId) (p : Payload) (c : Text) : Prop where
  allocation : s.world.create proto p = some (s.fresh,(s.put proto p c).world)
  creation : s.world.Created proto p s.fresh (s.put proto p c).world
  receiver : Live (s.put proto p c) s.fresh p c

theorem born (s : State S) (proto : Family → ObjectId) (valid : p.valid = true) (c) :
    Born s proto p c := by
  obtain ⟨index,w,eq,proof⟩ := s.world.created proto valid
  rw [World.create,valid] at eq
  cases eq
  refine ⟨?_,proof,⟨⟨_,proof.2.2.1⟩,proof.2.2.2.1,?_,valid⟩⟩
  · rw [World.create,valid];rfl
  · exact ite_eq_left rfl

theorem Live.older (prior : Live s i p c) : i ≠ s.fresh := by
  obtain ⟨_,node⟩ := prior.present
  exact Nat.ne_of_lt (Heap.node_lt node)

theorem Live.keep (prior : Live s i p c) (proto : Family → ObjectId) (q k) :
    Live (s.put proto q k) i p c := by
  obtain ⟨_,node⟩ := prior.present
  have frame := (s.world.push_preserves {prototype:=some (proto q.family)} (some q)).2 _ _ node
  exact ⟨⟨_,frame.1⟩,frame.2.trans prior.internal,(ite_eq_right prior.older).trans prior.calendar,
    prior.valid⟩

structure From (s : State S) (proto : Family → ObjectId) (f : Family) (text : Text)
    (r : Reading) : Prop where
  parsed : Temporal.ISO.Parsed f text r
  allocation : Born s proto r.payload iso

theorem fromString (s : State S) (proto : Family → ObjectId) {f src r}
    (ok : Temporal.ISO.convert f src = some r) : From s proto f src r :=
  ⟨Temporal.ISO.parsed ok,born s proto (Temporal.ISO.parsed ok).valid _⟩

abbrev Plain (p : Payload) := p.family = .date ∨ p.family = .dateTime

structure Changed (host : Host) (s : State S) (proto : Family → ObjectId)
    (i : ObjectId) (p : Payload) (c : Text) : Prop where
  brand : Plain p
  argument : Temporal.CalendarId.Accepts host true japanese
  before : Live s i p c
  distinct : i ≠ s.fresh
  allocation : Born s proto p japanese
  retained : Live (s.put proto p japanese) i p c

theorem withJapanese {host : Host} (supported : host.has japanese = true)
    (proto : Family → ObjectId) (plain : Plain p) (prior : Live s i p c) :
    Changed host s proto i p c :=
  ⟨plain,⟨japanese,.bare rfl rfl,supported⟩,prior,prior.older,born s proto prior.valid _,
    prior.keep ..⟩

end JsProof.Objects.Intl.DateCalendar
