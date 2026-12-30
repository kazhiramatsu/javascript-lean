import Test262TemporalDisplayGet

/-!
Method lookup, callability and receiver identity are established before
printing or allocating another Temporal object. Field assertions read
through the inherited accessors in the same unchanged heap.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

open TemporalHelpers (Helper)

inductive Request where
  | assertions (fields : List Access)
  | display (json : Bool) (s : Text)
  | copy (time : Bool) (fn : Helper) (args : List Literal)
  deriving Lean.ToExpr

def Request.helpers : Request → Bool
  | .copy .. => true
  | _ => false

def formatter (json : Bool) : Member := if json then .json else .text
def converter (time : Bool) : Member := if time then .time else .dateTime

def plain (v : View) (time : Bool) : Payload :=
  if time then .time v.civil.time else .dateTime v.civil.date v.civil.time

def allows (x : Source) (v : View) : Request → Bool
  | .assertions xs => !xs.isEmpty && xs.all (checkField x v)
  | .display json s => (formatter json).admits x && printed x v s
  | .copy time fn args =>
    (converter time).admits x && (plain v time).valid && TemporalHelpers.check (plain v time) fn args

structure Called (r : Realm) (ids : Methods) (x : Source) (v : View) (w : World S)
    (i : ObjectId) (k : Member) : Prop where
  callable : r.calls (ids k) = true
  method : ∀ call, Get call w.heap i (key k.name) (.object i) 2 (.normal (.object (ids k)),w.heap)
  brand : ∀ (A : Type) (fn : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require x.input.family) (.object i) [] w.heap fn = fn i [] w.heap
  slot : w.internal i = some v.point.payload

inductive Answered (r : Realm) (ids : Methods) (x : Source) (v : View)
    (w : World S) (i : ObjectId) : Request → World S → Prop where
  | fields : (!xs.isEmpty) = true → (∀ a, a ∈ xs → Loaded r ids x v w i a) →
      Answered r ids x v w i (.assertions xs) w
  | text : Called r ids x v w i (formatter json) → Printed x v s →
      Answered r ids x v w i (.display json s) w
  | plainValue : Called r ids x v w i (converter time) →
      TemporalText.Fresh r w ⟨plain v time,.utc⟩ t →
      TemporalHelpers.Matches (plain v time) fn args →
      Answered r ids x v w i (.copy time fn args) t

variable {S : Type} {w : World S} {i : ObjectId} {r : Realm} {ids : Methods}
  {a : Access} {v : View} {k : Member} {x : Source}

theorem method (av : Available r ids x w) (h : TemporalRound.Held r w v.point i)
    (cv : Resolved x v) (allow : k.admits x = true) (kind : k.getter = false) :
    Called r ids x v w i k := by
  have rd := ready h cv
  obtain ⟨_,parent,own⟩ := av.members k allow
  rw [Member.slot,kind,ite_eq_right (by decide : ¬ false = true)] at own
  refine ⟨av.callable _ allow,?_,fun _ fn => accepted rd.branded [] w.heap fn,h.slot⟩
  intro call
  obtain ⟨_,_,_,_,node⟩ := rd
  exact ⟨_,Search.parent node rfl rfl (.own parent own),Objects.Read.data⟩

theorem answer {q} (av : Available r ids x w) (h : TemporalRound.Held r w v.point i)
    (eq : view x = some v) (ok : allows x v q = true) :
    ∃ t, Answered r ids x v w i q t ∧ w.extendsHeap t := by
  cases q with
  | assertions xs =>
    obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,.fields ne (fun _ mem => load av h eq (Leap.every all _ mem)),World.unchanged _⟩
  | display json s =>
    obtain ⟨allow,ok⟩ := Bool.and_eq_true_iff.mp ok
    have call := method av h (resolved eq) allow (by cases json <;> rfl)
    exact ⟨_,.text call (printed_iso (resolved eq) ok),World.unchanged _⟩
  | copy time fn args =>
    obtain ⟨both,expected⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨allow,valid⟩ := Bool.and_eq_true_iff.mp both
    have call := method av h (resolved eq) allow (by cases time <;> rfl)
    obtain ⟨_,fresh,later⟩ := TemporalText.fresh r w (v := ⟨plain v time,.utc⟩) valid
    exact ⟨_,.plainValue call fresh (TemporalHelpers.matches_check expected),later⟩

end JsProof.Test262.TemporalDisplay
