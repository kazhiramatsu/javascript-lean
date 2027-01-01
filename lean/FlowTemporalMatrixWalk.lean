import FlowTemporalDenseSeries
import Test262TemporalMatrix

/-!
An iterator is opened once. A resumable segment executes one next
per row, then the body with the resulting heap. A single final next
establishes exhaustion. Both heaped calendar stores pass through cuts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

def walk (r : Host) (i : ObjectId) (cell : α → V) (body : α → TemporalDense.Program S)
    (k : Nat) (xs : List α) : TemporalDense.Program S :=
  seq (segment r.prior i cell body k xs) (next r.prior i (k + xs.length) none)

def loop (r : Host) (i : ObjectId) (cell : α → V) (body : α → TemporalDense.Program S)
    (xs : List α) : TemporalDense.Program S :=
  seq (start r.prior i) (walk r i cell body 0 xs)

variable {cell : α → V} {body : α → TemporalDense.Program S} {act : TemporalMatrix.Body α S}
  {ls rs : List α}

theorem walk_append :
    Pass (walk r i cell body k (ls ++ rs)) w a t b ↔
    ∃ u l, Pass (segment r.prior i cell body k ls) w a u l ∧
      Pass (walk r i cell body (k + ls.length) rs) u l t b := by
  rw [walk,seq_iff,List.length_append,← Nat.add_assoc]
  constructor
  · rintro ⟨u,l,rows,stop⟩
    obtain ⟨m,z,pre,post⟩ := segment_append.mp rows
    exact ⟨m,z,pre,seq_iff.mpr ⟨u,l,post,stop⟩⟩
  · rintro ⟨m,z,pre,last⟩
    obtain ⟨u,l,post,stop⟩ := seq_iff.mp last
    exact ⟨u,l,segment_append.mpr ⟨m,z,pre,post⟩,stop⟩

def Implements (body : α → TemporalDense.Program S) (act : TemporalMatrix.Body α S) : Prop :=
  ∀ x w a u l, Pass (body x) w a u l ↔ act x w a u l

theorem walk_step {x : α} :
    Pass (walk r i cell body k (x::ls)) w a t b ↔
    ∃ m u l, TemporalBoundary.Dense.Yield r.prior i k w (cell x) m ∧
      Pass (body x) m a u l ∧ Pass (walk r i cell body (k+1) ls) u l t b := by
  rw [walk,seq_iff,segment,List.length_cons,Nat.add_succ k ls.length,← Nat.succ_add k ls.length]
  constructor
  · rintro ⟨z,d,steps,last⟩
    obtain ⟨m,h,read,rest⟩ := seq_iff.mp steps
    obtain ⟨yes,rfl⟩ := yield_iff.mp read
    obtain ⟨u,l,one,later⟩ := seq_iff.mp rest
    exact ⟨m,u,l,yes,one,seq_iff.mpr ⟨z,d,later,last⟩⟩
  · rintro ⟨m,u,l,yes,one,tail⟩
    obtain ⟨z,d,later,last⟩ := seq_iff.mp tail
    exact ⟨z,d,seq_iff.mpr ⟨m,_,yield_iff.mpr ⟨yes,rfl⟩,seq_iff.mpr ⟨u,l,one,later⟩⟩,last⟩

theorem walk_iff (ok : Implements body act) :
    Pass (walk r i cell body k ls) w a t b ↔
      TemporalMatrix.Walk r i cell act k ls w a t b := by
  induction ls generalizing k w a with
  | nil =>
    rw [walk,seq_iff,segment,List.length_nil,Nat.add_zero]
    constructor
    · rintro ⟨u,l,first,last⟩
      obtain ⟨rfl,rfl⟩ := skip_iff.mp first
      obtain ⟨done,rfl⟩ := stop_iff.mp last
      exact .stop done
    · intro h
      cases h with
      | stop done => exact ⟨_,_,skip_iff.mpr ⟨rfl,rfl⟩,stop_iff.mpr ⟨done,rfl⟩⟩
  | cons x xs ih =>
    rw [walk_step]
    constructor
    · rintro ⟨m,u,l,read,one,tail⟩
      exact .step read ((ok _ _ _ _ _).mp one) (ih.mp tail)
    · intro h
      cases h with
      | step read one tail => exact ⟨_,_,_,read,(ok _ _ _ _ _).mpr one,ih.mpr tail⟩

theorem loop_iff (ok : Implements body act) :
    Pass (loop r i cell body ls) w a t b ↔ TemporalMatrix.Loop r i cell act ls w a t b := by
  rw [loop,seq_iff]
  constructor
  · rintro ⟨m,l,start,steps⟩
    obtain ⟨opened,rfl⟩ := start_iff.mp start
    exact ⟨m,opened,(walk_iff ok).mp steps⟩
  · rintro ⟨m,opened,steps⟩
    exact ⟨m,_,start_iff.mpr ⟨opened,rfl⟩,(walk_iff ok).mpr steps⟩

end JsProof.Test262.TemporalMatrixComposition
