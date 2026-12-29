import Test262TemporalLeapCall

/-!
One assignment creates one object. Reusing arg preserves its identity through
fresh Temporal results and any caught errors. Project the keys that each
family reads, including the missing calendar and subsecond properties.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

def fields (b : Bag) : TemporalTypes.Bag :=
  [(.year,.int b.year),(.month,.int b.month),(.day,.int b.day),
   (.hour,.int b.hour),(.minute,.int b.minute),(.second,.int b.second)]

def keys (f : Family) : List TemporalTypes.Part :=
  (if f = .time then [] else [.calendar]) ++ TemporalTypes.fields false f

def expected (b : Bag) : TemporalTypes.Part → Option TemporalTypes.Atom
  | .year => some (.int b.year)
  | .month => some (.int b.month)
  | .day => some (.int b.day)
  | .hour => some (.int b.hour)
  | .minute => some (.int b.minute)
  | .second => some (.int b.second)
  | _ => none

theorem contents (b : Bag) (k : TemporalTypes.Part) :
    TemporalTypes.lookup k (fields b) = expected b k := by cases k <;> rfl

theorem date_keys (f : Family) (h : f = .date ∨ f = .monthDay ∨ f = .yearMonth) :
    TemporalTypes.Part.second ∉ keys f := by
  rcases h with rfl|rfl|rfl <;> decide

inductive Assigned (r : Realm) (w : World S) : Source → V → World S → Prop where
  | text : Assigned r w (.text t) (.primitive (.text t)) w
  | bag : TemporalTypes.Made r w (fields a) i t → Assigned r w (.fields a) (.object i) t

inductive Held (r : Realm) (w : World S) : Source → V → Prop where
  | text : Held r w (.text s) (.primitive (.text s))
  | bag : TemporalTypes.Stored r (fields a) i w → Held r w (.fields a) (.object i)

inductive Read (f : Family) (w : World S) : Source → V → Prop where
  | text : Read f w (.text s) (.primitive (.text s))
  | bag : w.internal i = none →
      (∀ k ∈ keys f, TemporalTypes.Seen w i k (expected a k)) →
      Read f w (.fields a) (.object i)

variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j : ObjectId} {src : Source} {arg : V} {x : Step} {strict : Bool}

theorem assign (r : Realm) (w : World S) (src : Source) :
    ∃ arg t, Assigned r w src arg t ∧ Held r t src arg ∧ w.extendsHeap t := by
  cases src with
  | text _ => exact ⟨_,_,.text,.text,World.unchanged _⟩
  | fields a =>
    obtain ⟨_,_,new,held,ext⟩ := TemporalTypes.made r w (fields a)
    exact ⟨_,_,.bag new,.bag held,ext⟩

theorem Held.more (ctx : Held r w src arg) (wu : w.extendsHeap u) : Held r u src arg := by
  cases ctx with
  | text => exact .text
  | bag stored => exact .bag (stored.preserved wu)

theorem Held.read (ctx : Held r w src arg) (clean : TemporalTypes.Clean r w) (f : Family) :
    Read f w src arg := by
  cases ctx with
  | text => exact .text
  | bag stored =>
    refine .bag stored.2 (fun k _ => ?_)
    rw [← contents]
    exact stored.read clean k

def zoned (r : Realm) (arg : V) : Object :=
  let o : Object := {prototype := some r.objectProto}
  (o.put (key "plainTime") (.fresh arg)).put (key "timeZone") (.fresh (GeneratorMeta.str "UTC"))

structure Wrapped (w : World S) (j : ObjectId) (arg : V) : Prop where
  zone : IntrinsicOwn.Reads w.heap j (key "timeZone") (GeneratorMeta.str "UTC")
  time : IntrinsicOwn.Reads w.heap j (key "plainTime") arg

theorem wrapped (r : Realm) (w : World S) (arg : V) :
    Wrapped (w.push (zoned r arg) none) w.heap.nodes.length arg := by
  have node := (World.push_state w (zoned r arg) none).2.1
  constructor
  · exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node (Object.own_put _ _ _)
  · apply IntrinsicOwn.reads (w := true) (e := true) (c := true) node
    have ne : key "plainTime" ≠ key "timeZone" := by decide
    unfold zoned
    rw [Object.own_put_other _ ne,Object.own_put]
    rfl

end JsProof.Test262.TemporalLeap
