import Test262TemporalDurationStringSyntax

/-!
A bound constructor result retains its payload, identity, and prototype
under every subsequent fresh allocation. Result names are reserved even
though this fragment consumes them in the immediately following check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {i j : ObjectId} {x y : Payload} {d : Duration} {name : String}
  {e : Env} {q : Call} {a : Argument} {out : Result} {strict : Bool}

structure Stored (r : Realm) (w : World S) (i : ObjectId) (x : Payload) : Prop where
  valid : x.valid = true
  slot : w.internal i = some x
  node : w.heap.node i = some {prototype := some (r.prototype x.family)}

theorem Stored.keep (h : Stored r w i x) (ext : w.extendsHeap t) : Stored r t i x :=
  ⟨h.valid,(ext.2 _ _ h.node).2.trans h.slot,(ext.2 _ _ h.node).1⟩

theorem Stored.ready (h : Stored r w i x) : Ready r w x.family i :=
  ⟨x,h.slot,rfl,h.valid,h.node⟩

theorem stored (h : w.Created r.prototype x i t) : Stored r t i x :=
  ⟨h.1,h.2.2.2.1,h.2.2.1⟩

def Locals (r : Realm) (w : World S) (e : Env) :=
  ∀ name v, lookup e name = some v → ∃ i, Stored r w i v

theorem Locals.keep (h : Locals r w e) (ext : w.extendsHeap t) : Locals r t e := by
  intro name x found
  obtain ⟨i,saved⟩ := h name x found
  exact ⟨i,saved.keep ext⟩

theorem Locals.bind (h : Locals r w e) (name : String) (value : Stored r w i x) :
    Locals r w ((name,some x)::e) := by
  intro n v found
  rw [lookup] at found
  split at found
  · cases found; exact ⟨i,value⟩
  · exact h n v found

theorem Locals.reserve_result {n next} (h : Locals r w e) (ok : reserve e n = some next) :
    Locals r w next := by
  cases n with
  | none => cases ok; exact h
  | some name =>
    rw [reserve] at ok
    split at ok
    · cases ok
      intro n v found
      rw [lookup] at found
      split at found
      · cases found
      · exact h n v found
    · cases ok

structure Make (r : Realm) (w : World S) (x : Payload) (i : ObjectId) (t : World S) : Prop where
  result : w.create r.prototype x = some (i,t)
  created : w.Created r.prototype x i t

theorem allocate (r : Realm) (w : World S) (ok : x.valid = true) :
    ∃ i t, Make r w x i t ∧ Stored r t i x ∧ w.extendsHeap t := by
  obtain ⟨i,t,run,h⟩ := World.created w r.prototype ok
  exact ⟨i,t,⟨run,h⟩,stored h,h.2.2.2.2.2.2⟩

theorem make_duration (r : Realm) (w : World S) (ok : d.valid = true) :
    ∃ i t, Make r w (.duration d) i t ∧ Stored r t i (.duration d) ∧ w.extendsHeap t :=
  allocate r w (x := .duration d) ok

end JsProof.Test262.TemporalDurationString
