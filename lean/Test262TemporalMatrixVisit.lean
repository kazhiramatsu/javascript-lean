import Test262TemporalMatrixRealm

/-!
A full for-of loop requests the final result. A fixed array pattern
instead requests exactly as many values as there are binding elements,
then runs IteratorClose with the original iterator as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {k : Nat} {xs ys left right : List V}

inductive Take (r : Host) (i : ObjectId) : Nat → List V → World S → World S → Prop where
  | done {n : Nat} {s : World S} : Take r i n [] s s
  | step {k : Nat} {w t u : World S} {xs : List V} {x : V} : TemporalBoundary.Dense.Yield r.prior i k w x t →
      Take r i (k+1) xs t u → Take r i k (x::xs) w u

theorem take (array : TemporalBoundary.Dense.Table r.prior w i xs) (hit : xs.drop k = left ++ right) :
    ∃ t, Take r i k left w t ∧ w.extendsHeap t := by
  induction left generalizing k w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons v vs ih =>
    rw [List.cons_append] at hit
    have first := TemporalBoundary.Dense.pull array hit
    obtain ⟨t,tail,keep⟩ := ih (array.keep first.kept) (TemporalBoundary.Dense.position hit).2.2
    exact ⟨t,.step first tail,World.append first.kept keep⟩

def Pattern (r : Host) (i : ObjectId) (xs : List V) (w t : World S) :=
  ∃ m, TemporalBoundary.Dense.Opened r.prior w i m ∧ Take r i 0 xs m t ∧ Closes t w.heap.nodes.length

theorem pattern {params : Params} (ready : Ready r params w)
    (array : TemporalBoundary.Dense.Table r.prior w i xs) :
    ∃ t, Pattern r i xs w t ∧ w.extendsHeap t := by
  obtain ⟨m,start⟩ := TemporalBoundary.Dense.opened ready.methods array
  obtain ⟨t,steps,ex⟩ := take (r := r) (array.keep start.kept)
    (left := xs) (right := []) (k := 0) (by rw [List.drop_zero,List.append_nil])
  have node : m.heap.node w.heap.nodes.length = some {prototype := some r.iterProto} := by
    rw [start.iterator]
    exact w.heap.node_allocate _
  have keep := World.append start.kept ex
  exact ⟨t,⟨m,start,steps,close (ready.keep keep) (ex.2 _ _ node).1⟩,keep⟩

variable {α : Type} {gs all : List α} {cell : α → V}
abbrev Body (α S : Type) := α → World S → Calendars → World S → Calendars → Prop
variable {body : Body α S}

inductive Walk (r : Host) (i : ObjectId) (cell : α → V) (body : Body α S) :
    Nat → List α → World S → Calendars → World S → Calendars → Prop where
  | stop {k : Nat} {a : Calendars} {w t : World S} : TemporalBoundary.Dense.Stop r.prior i k w t → Walk r i cell body k [] w a t a
  | step {k : Nat} {a b : Calendars} {w t u : World S} {gs : List α}
      {item : α} {final : World S} {last : Calendars} :
      TemporalBoundary.Dense.Yield r.prior i k w (cell item) t → body item t a u b →
      Walk r i cell body (k+1) gs u b final last →
      Walk r i cell body k (item::gs) w a final last

def Loop (r : Host) (i : ObjectId) (cell : α → V) (body : Body α S)
    (gs : List α) (w : World S) (a : Calendars) (t : World S) (b : Calendars) :=
  ∃ m, TemporalBoundary.Dense.Opened r.prior w i m ∧ Walk r i cell body 0 gs m a t b

def Closed (body : Body α S) (all : List α) (start : World S) (slots : Calendars) :=
  ∀ x ∈ all, ∀ w a, Extension start slots w a →
    ∃ t b, body x w a t b ∧ Extension w a t b

theorem walk {start : World S} {store : Calendars} (total : Closed body all start store)
    (table : TemporalBoundary.Dense.Table r.prior w i (all.map cell)) (before : Extension start store w a)
    (here : (all.map cell).drop k = gs.map cell) (within : ∀ x ∈ gs, x ∈ all) :
    ∃ t b, Walk r i cell body k gs w a t b ∧ Extension w a t b := by
  induction gs generalizing k w a with
  | nil =>
    have endOf := TemporalBoundary.Dense.stop table here
    exact ⟨_,_,.stop endOf,same endOf.kept a⟩
  | cons x xs ih =>
    rw [List.map_cons] at here
    have reply := TemporalBoundary.Dense.pull table here
    have first := same reply.kept a
    obtain ⟨u,b,step,next⟩ := total x (within x (.head _)) _ _ (before.trans first)
    have ex := first.trans next
    obtain ⟨t,c,steps,keep⟩ := ih (table.keep ex.kept) (before.trans ex)
      (TemporalBoundary.Dense.position here).2.2 (fun y h => within y (.tail _ h))
    exact ⟨t,c,.step reply step steps,ex.trans keep⟩

theorem loop {params : Params} (ready : Ready r params w) (total : Closed body all w a)
    (table : TemporalBoundary.Dense.Table r.prior w i (all.map cell)) :
    ∃ t b, Loop r i cell body all w a t b ∧ Extension w a t b := by
  obtain ⟨m,h⟩ := TemporalBoundary.Dense.opened ready.methods table
  have ex := same h.kept a
  obtain ⟨t,b,steps,done⟩ := walk (r := r) total (table.keep h.kept) ex
    (gs := all) List.drop_zero (fun _ h => h)
  exact ⟨t,b,⟨m,h,steps⟩,ex.trans done⟩

end JsProof.Test262.TemporalMatrix
