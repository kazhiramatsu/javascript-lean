import Test262TemporalShiftSeriesCreate

/-!
Retain a single location for each local reference. Reusing a duration
as both receiver and argument must use exactly the same object ID, even
if other live objects have equal internal slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}
open TemporalDurationString (reserve)
abbrev Locations := String → ObjectId
variable {loc : Locations} {name : String}

def put (loc : Locations) (name : String) (i : ObjectId) : Locations :=
  fun n => if n = name then i else loc n

def Locals (m : Host) (w : World S) (e : Env) (loc : Locations) :=
  ∀ n x, TemporalDurationString.lookup e n = some x → Stored m.base w (loc n) x

theorem Locals.keep (h : Locals m w e loc) (ext : w.extendsHeap t) : Locals m t e loc :=
  fun n _ hit => (h n _ hit).keep ext

theorem Locals.push (h : Locals m w e loc) (n : String) (value : Stored m.base w i x) :
    Locals m w ((n,some x)::e) (put loc n i) := by
  intro k v found
  rw [TemporalDurationString.lookup] at found
  unfold put
  split
  · rename_i eq
    rw [ite_eq_left eq] at found
    cases found
    exact value
  · rename_i ne
    rw [ite_eq_right ne] at found
    exact h _ _ found

theorem Locals.used {next : Env} {n : Option String} (h : Locals m w e loc)
    (new : reserve e n = some next) : Locals m w next loc := by
  cases n with
  | none => cases new; exact h
  | some k =>
    rw [reserve] at new
    split at new
    · cases new
      intro name v found
      rw [TemporalDurationString.lookup] at found
      split at found
      · cases found
      · exact h _ _ found
    · cases new

inductive ValueOf (strict : Bool) (m : Host) (w : World S) (e : Env) (loc : Locations) :
    Base → Payload → ObjectId → World S → Prop where
  | localRef {n : String} {x : Payload} :
      TemporalDurationString.lookup e n = some x → Stored m.base w (loc n) x →
      ValueOf strict m w e loc (.variableRef n) x (loc n) w
  | inlineValue {a : Init} {x : Payload} {i : ObjectId} {t : World S} :
      Created strict m w a x i t → ValueOf strict m w e loc (.inlineValue a) x i t

theorem evaluate (strict : Bool) (ctx : Context m f w) (locals : Locals m w e loc)
    (ok : b.eval f e = some x) :
    ∃ i t, ValueOf strict m w e loc b x i t ∧ Stored m.base t i x ∧ w.extendsHeap t := by
  cases b with
  | variableRef n =>
    have held := locals n _ ok
    exact ⟨_,_,.localRef ok held,held,World.unchanged _⟩
  | inlineValue a =>
    obtain ⟨i,t,made⟩ := create strict ctx (a := a) ok
    exact ⟨_,_,.inlineValue made,made.held,made.ext⟩

end JsProof.Test262.TemporalShiftSeries
