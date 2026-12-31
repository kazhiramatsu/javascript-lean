import ObjectTemporalCalendarSumReason
import Test262TemporalDurationRoundedSumRealm
import Test262TemporalDurationStringCall

/-!
A declaration creates a fresh Duration and binds its identity to an immutable local. Later heap extensions preserve every existing binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CalendarSum (reason Excluded excluded)
open Resolution (save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm}

structure Home (r : Realm) (sub : Bool) (w : World S) : Prop where
  live : Live r (action sub) w
  clean : Clean r w
  ctor : r.calls r.ctor = true

theorem Home.keep (h : Home r sub w) (ext : w.extendsHeap t) : Home r sub t :=
  ⟨h.live.preserved ext,h.clean.preserved ext,h.ctor⟩

theorem present (sub : Bool) : ∃ r, ∃ w : World Unit, Home r sub w := by
  have h := TemporalDurationRoundedSum.Example.context sub
  exact ⟨_,_,h.heap.main,h.heap.clean,h.access.canConstruct⟩

abbrev Locals := List (String × Duration)
abbrev Ids := String → Option ObjectId

def lookup (name : String) : Locals → Option Duration
  | [] => none
  | (key,x)::xs => if name = key then some x else lookup name xs

def bind (ids : Ids) (name : String) (i : ObjectId) : Ids :=
  fun k => if k = name then some i else ids k

def LiveBindings (r : Realm) (w : World S) (xs : Locals) (ids : Ids) :=
  ∀ name d, lookup name xs = some d → ∃ i, ids name = some i ∧ Stored r w i (.duration d)

variable {xs : Locals} {ids : Ids} {name : String} {ns : List Int}

theorem LiveBindings.keep (h : LiveBindings r w xs ids) (ext : w.extendsHeap t) :
    LiveBindings r t xs ids := by
  intro n v hit
  obtain ⟨_,id,slot⟩ := h n v hit
  exact ⟨_,id,slot.keep ext⟩

theorem LiveBindings.add (h : LiveBindings r w xs ids) (s : Stored r w i (.duration d)) :
    LiveBindings r w ((name,d)::xs) (bind ids name i) := by
  intro n v hit
  rw [lookup] at hit
  unfold bind
  by_cases eq : n = name
  · rw [ite_eq_left eq] at hit ⊢
    cases hit
    exact ⟨_,rfl,s⟩
  · rw [ite_eq_right eq] at hit ⊢
    exact h n v hit

def ctor (ns : List Int) : Input := ⟨.duration,ns.map Literal.integer⟩

def init (ns : List Int) : Option Duration := do
  let some (.duration d) := (ctor ns).evaluate | none
  guard (save d = some d)
  return d

structure Declared (strict : Bool) (r : Realm) (w : World S) (ns : List Int)
    (d : Duration) (i : ObjectId) (t : World S) : Prop where
  callee : Resolved strict w.heap r.root r.ctor (.ctor "Duration")
  callable : r.calls r.ctor = true
  input : (ctor ns).Valid (.duration d)
  exact : Saved d d
  made : Make r w (.duration d) i t
  slot : Stored r t i (.duration d)

theorem declare (strict : Bool) (h : Home r sub w) (ok : init ns = some d) :
    ∃ i t, Declared strict r w ns d i t ∧ w.extendsHeap t := by
  unfold init at ok
  cases eq : (ctor ns).evaluate with
  | none => rw [eq] at ok; cases ok
  | some x =>
    rw [eq] at ok
    cases x <;> try cases ok
    rename_i v
    simp only [guard] at ok
    split at ok
    · next equal =>
      cases ok
      have exact := Resolution.saved equal
      obtain ⟨_,_,made,slot,ext⟩ := make_duration r w exact.output
      exact ⟨_,_,⟨resolved _ (.ctor h.live.first),h.ctor,TemporalConstruct.valid eq,exact,
        made,slot⟩,ext⟩
    · cases ok

end JsProof.Test262.TemporalCalendarSum
