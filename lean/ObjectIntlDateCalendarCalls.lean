import ObjectIntlDateCalendarRange

/-!
Two independent successful argument evaluations in lexical order. For an incompatible calendar, relabel just the second allocated Plain value. For a dissimilar pair no calendar is consulted and the rejected receiver never reaches a formatting continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCalendar
open Values (Text)
open Temporal (Family)
open Temporal.ISO (Reading Parsed)
open Temporal.CalendarId (Host)

variable {S : Type} {s : State S} {a b : Family} {u v : Text} {l r : Reading}
    {proto : Family → ObjectId}

def State.from (s : State S) (proto : Family → ObjectId) (l : Reading) := s.put proto l.payload iso
def State.pair (s : State S) (proto : Family → ObjectId) (l r : Reading) := (s.from proto l).from proto r
def State.relabel (s : State S) (proto : Family → ObjectId) (r : Reading) :=
  s.put proto r.payload japanese

structure Pair (s : State S) (proto : Family → ObjectId) (a b : Family)
    (u v : Text) (l r : Reading) : Prop where
  first : From s proto a u l
  second : From (s.from proto l) proto b v r
  distinct : s.fresh ≠ (s.from proto l).fresh
  left : Live (s.pair proto l r) s.fresh l.payload iso
  right : Live (s.pair proto l r) (s.from proto l).fresh r.payload iso

theorem pair (s : State S) (proto : Family → ObjectId) (x : Parsed a u l) (y : Parsed b v r) :
    Pair s proto a b u v l r := by
  have x₁ := fromString s proto x.run
  have y₁ := fromString (s.from proto l) proto y.run
  have left := x₁.allocation.receiver
  exact ⟨x₁,y₁,left.older,left.keep ..,y₁.allocation.receiver⟩

variable {brand : Slots} {id : ObjectId}

theorem Pair.mismatch (args : Pair s proto .instant .dateTime u v l r)
    (ready : brand id Service.dateTime.name = true) (ops : Strings.Ops S) :
    let t := s.pair proto l r
    DateKind.Rejects brand t.world.slots ops t.world.heap (.object id)
      (.object s.fresh) (.object (s.from proto l).fresh) t.world.heap := by
  have left := args.first.parsed.brand
  have right := args.second.parsed.brand
  have x : l.payload.family ≠ .duration := by rw [left];decide
  have y : r.payload.family ≠ .duration := by rw [right];decide
  apply (DateKind.rejects_iff ready rfl (.slot (args.left.typed x)) (.slot (args.right.typed y))).mpr
  apply DateKind.distinct (f:=.instant) (by decide)
  · exact (args.left.slots _).trans (decide_eq_true left)
  · exact (args.right.slots _).trans (decide_eq_false (by rw [right];decide))

def State.changed (s : State S) (proto : Family → ObjectId) (l r : Reading) :=
  (s.pair proto l r).relabel proto r

structure Calendar (s : State S) (proto : Family → ObjectId) (a : Family)
    (u v : Text) (l r : Reading) : Prop extends Pair s proto a a u v l r where
  plain : Plain l.payload
  label : ∀ host : Host, host.has japanese = true →
    Changed host (s.pair proto l r) proto (s.from proto l).fresh r.payload iso
  kept : Live (s.changed proto l r) s.fresh l.payload iso
  replaced : Live (s.changed proto l r) (s.pair proto l r).fresh r.payload japanese

theorem calendar (s : State S) (proto : Family → ObjectId) (kind : a = .date ∨ a = .dateTime)
    (x : Parsed a u l) (y : Parsed a v r) : Calendar s proto a u v l r := by
  have args := pair s proto x y
  have plain : Plain l.payload := by unfold Plain; rw [x.brand];exact kind
  have other : Plain r.payload := by unfold Plain; rw [y.brand];exact kind
  refine ⟨args,plain,fun _ h => withJapanese h _ other args.right,args.left.keep ..,?_⟩
  exact (born (s.pair proto l r) proto y.valid japanese).receiver

theorem Calendar.mixed (args : Calendar s proto a u v l r)
    (ready : brand id Service.dateTime.name = true) {active} (wrong : japanese ≠ active) (error) :
    CalendarError (s.changed proto l r) s.fresh (s.pair proto l r).fresh id brand active error :=
  incompatible args.kept args.replaced (args.first.parsed.brand.trans args.second.parsed.brand.symm)
    args.plain ready wrong

end JsProof.Objects.Intl.DateCalendar
