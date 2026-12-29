import Test262TemporalMergeObserve
import Test262TemporalTypesObject

/-!
The date bags have primitive own data properties. There are no
callbacks or own-key enumeration. Equivalence is pointwise Get at
every date, clock and calendar key, including absent properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

open Objects
open TemporalTypes (Bag Part Atom Clean Made Seen Stored)
open GeneratorMeta (ascii key str)

def property (f : Fields) : Part → Option Atom
  | .day => f.day.map fun n => .int n
  | .month => f.month.map fun n => .int n
  | .monthCode => f.monthCode.map fun c => .text (ascii c.text)
  | .year => f.year.map .int
  | .era => f.era.map fun a => .text (ascii a)
  | .eraYear => f.eraYear.map .int
  | _ => none

def origin (p : Params) (input : Fields) : Part → Option Atom
  | .calendar => some (.text (ascii p.system.name))
  | .timeZone => if p.kind = .zoned then some (.text (ascii "UTC")) else none
  | .hour => (clockFor p.kind).map fun t => .int t.hour
  | .minute => (clockFor p.kind).map fun t => .int t.minute
  | k => property input k

abbrev Source := Part → Option Atom

def materialize (f : Source) : List Part → Bag
  | [] => []
  | k::ks =>
    match f k with
    | none => materialize f ks
    | some x => (k,x) :: materialize f ks

theorem reads (f : Source) (k : Part) (xs : List Part) :
    TemporalTypes.lookup k (materialize f xs) = if k ∈ xs then f k else none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [materialize]
    cases h : f a with
    | none =>
      change TemporalTypes.lookup k (materialize f xs) = _
      rw [ih]
      by_cases e : k = a
      · subst k
        rw [ite_eq_left List.mem_cons_self,h]
        split <;> rfl
      · simp only [List.mem_cons,e,false_or]
    | some x =>
      change TemporalTypes.lookup k ((a,x) :: materialize f xs) = _
      rw [TemporalTypes.lookup,ih]
      by_cases e : k = a
      · subst k
        rw [ite_eq_left List.mem_cons_self,h,ite_eq_left rfl]
      · rw [ite_eq_right e]
        simp only [List.mem_cons,e,false_or]

def bag (f : Source) := materialize f TemporalTypes.parts

theorem lookup (f : Source) (k : Part) : TemporalTypes.lookup k (bag f) = f k := by
  have mem : k ∈ TemporalTypes.parts := by cases k <;> decide
  rw [bag,reads,ite_eq_left mem]

structure Prepared (r : TemporalInvalid.Realm) (w : World S) (f : Source) (i : ObjectId)
    (t : World S) : Prop where
  made : Made r w (bag f) i t
  stored : Stored r (bag f) i t
  get : ∀ k, Seen t i k (f k)
  kept : w.extendsHeap t

theorem prepare {w : World S} {r : TemporalInvalid.Realm} (live : Clean r w) (f : Source) :
    ∃ i t, Prepared r w f i t := by
  obtain ⟨i,t,a,b,c⟩ := TemporalTypes.made r w (bag f)
  refine ⟨i,t,a,b,?_,c⟩
  intro k
  rw [← lookup f k]
  exact b.read (live.preserved c) k

def options (r : TemporalInvalid.Realm) :=
  ({prototype := some r.objectProto} : Object).put (key "overflow")
    (.data (str "reject") true true true)

def OptionAt (r : TemporalInvalid.Realm) (w : World S) (i : ObjectId) :=
  w.heap.node i = some (options r) ∧ w.internal i = none

theorem OptionAt.read {r : TemporalInvalid.Realm} {w : World S} {i : ObjectId} (h : OptionAt r w i) :
    ∀ call, Get call w.heap i (key "overflow") (.object i) 1 (.normal (str "reject"),w.heap) := by
  intro call
  exact ⟨_,Search.own h.1 (Object.own_put _ _ _),Objects.Read.data⟩

theorem OptionAt.keep {r : TemporalInvalid.Realm} {w t : World S} {i : ObjectId}
    (h : OptionAt r w i) (ex : w.extendsHeap t) : OptionAt r t i :=
  ⟨(ex.2 _ _ h.1).1,(ex.2 _ _ h.1).2.trans h.2⟩

end JsProof.Test262.TemporalMerge
