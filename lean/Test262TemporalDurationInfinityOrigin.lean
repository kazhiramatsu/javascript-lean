import Test262TemporalFraction

/-!
Keep the receiver's actual source. For the numeric ISO record form
of from, read the fields in specification order before allocating
the result. Only in-range inputs are admitted, so constrain does
not change any component. For an Instant, multiply exact integral
milliseconds by one million to obtain the epoch slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

open TemporalTypes (Bag Made Stored Access order scan)
open TemporalConstruct (Input Literal)

inductive Origin where
  | absent
  | duration (args : List Literal)
  | epoch (ms : Nat)
  | record (family : Family) (xs : Bag)
  deriving Lean.ToExpr

def integer (xs : Bag) (k : Part) : Literal :=
  match TemporalTypes.lookup k xs with
  | some (.int z) => .integer z
  | _ => .missing

def clock := [Part.hour,.minute,.second,.millisecond,.microsecond,.nanosecond]

def columns : Family → List Part
  | .date => [.year,.month,.day]
  | .dateTime => [.year,.month,.day] ++ clock
  | .time => clock
  | .yearMonth => [.year,.month]
  | _ => []

def canonical (f : Family) (xs : Bag) : Input :=
  ⟨f,(columns f).map (integer xs)⟩

def Origin.binding : Origin → Option Fixture
  | .absent => none
  | .duration args => some ⟨"instance",⟨.duration,args⟩⟩
  | .epoch ms => some ⟨"instance",⟨.instant,[.big (Int.ofNat ms * 1000000)]⟩⟩
  | .record f xs => some ⟨"instance",canonical f xs⟩

def admissible (f : Family) (x : Part × TemporalTypes.Atom) :=
  decide (x.1 ∈ columns f) && match x.2 with
    | .int z => (Literal.integer z).safe
    | _ => false

def Origin.allowed : Origin → Bool
  | .absent | .duration _ => true
  | .epoch ms => (Literal.integer ms).safe
  | .record f xs =>
    !xs.isEmpty && xs.all (admissible f) && decide (scan xs (order false f) = some .proceed)

variable {S : Type} {w t : World S} {r : Realm} {origin : Origin}

inductive PreparedOrigin (r : Realm) (w : World S) : Origin → World S → Prop where
  | absent : PreparedOrigin r w .absent w
  | duration (xs) : PreparedOrigin r w (.duration xs) w
  | epoch (ms : Nat) : (Literal.integer ms).Exact →
      PreparedOrigin r w (.epoch ms) w
  | record {f : Family} {xs : Bag} {i u} :
      xs.isEmpty = false → (∀ x, x ∈ xs → admissible f x = true) →
      Made r w xs i u → Stored r xs i u → Access u i xs (order false f) .proceed →
      PreparedOrigin r w (.record f xs) u

theorem prepare (h : Clean r w) (ok : origin.allowed = true) :
    ∃ t, PreparedOrigin r w origin t ∧ w.extendsHeap t := by
  cases origin with
  | absent => exact ⟨_,.absent,World.unchanged _⟩
  | duration xs => exact ⟨_,.duration _,World.unchanged _⟩
  | epoch ms => exact ⟨_,.epoch _ (Literal.exact_value ok),World.unchanged _⟩
  | record f xs =>
    simp only [Origin.allowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨i,t,init,held,e⟩ := TemporalTypes.made r w xs
    exact ⟨_,.record ok.1.1 ((Values.checked_all _ _).mp ok.1.2) init held
      (TemporalTypes.access held (h.preserved e) ok.2),e⟩

theorem epoch_payload {ms : Nat} {v} (ok : (Input.mk .instant [.big (Int.ofNat ms * 1000000)]).Valid v) :
    v = .instant (Int.ofNat ms * 1000000) := by
  have ev : some (Payload.instant (Int.ofNat ms * 1000000)) = some v := ok.2.1
  exact (Option.some.inj ev).symm

end JsProof.Test262.TemporalDurationInfinity
