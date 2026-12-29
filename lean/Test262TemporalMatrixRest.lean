import Test262TemporalMatrixAppend

/-!
Model the unobservable rest array as a private object until its lexical
initialization. Its index and length change after each successful next,
never before that read. Publish the exact completed contents after done.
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

open ArrayCallback.Dense (buffer)
open Objects.Arrays
open Objects.Assign (indexKey)

inductive Collect (r : Host) (i : ObjectId) :
    Nat → List V → List V → World S → World S → Prop where
  | stop : TemporalBoundary.Dense.Stop r.prior i n w t → Collect r i n acc [] w t
  | next : TemporalBoundary.Dense.Yield r.prior i n w x t →
      writeElement (buffer (some r.arrayProto) acc) acc.length true (indexKey acc.length) x =
        (true,buffer (some r.arrayProto) (acc ++ [x])) →
      Collect r i (n+1) (acc ++ [x]) xs t u → Collect r i n acc (x::xs) w u

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}
variable {k : Nat} {xs all acc : List V}

theorem collectRest (array : TemporalBoundary.Dense.Table r.prior w i all) (hit : all.drop k = xs)
    (ok : acc.length + xs.length ≤ maxLength) :
    ∃ t, Collect r i k acc xs w t ∧ w.extendsHeap t := by
  induction xs generalizing acc k w with
  | nil =>
    have endOf := TemporalBoundary.Dense.stop array hit
    exact ⟨_,.stop endOf,endOf.kept⟩
  | cons x xs ih =>
    have first := TemporalBoundary.Dense.pull array hit
    rw [List.length_cons,Nat.add_succ] at ok
    have small := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right acc.length xs.length)) ok
    have fits : (acc ++ [x]).length + xs.length ≤ maxLength := by
      rw [List.length_append,List.length_singleton,Nat.succ_add]
      exact ok
    obtain ⟨t,steps,ex⟩ := ih (array.keep first.kept) (TemporalBoundary.Dense.position hit).2.2 fits
    exact ⟨t,.next first (extend _ _ _ small) steps,World.append first.kept ex⟩

def Split (r : Host) (i : ObjectId) (front rest : List V) (w : World S)
    (j : ObjectId) (t : World S) :=
  ∃ m u v, TemporalBoundary.Dense.Opened r.prior w i m ∧ Take r i 0 front m u ∧
    Arrays.literal (some r.arrayProto) [] = some (buffer (some r.arrayProto) []) ∧
    Collect r i front.length [] rest u v ∧ TemporalBoundary.Dense.Build r.prior v rest j t

theorem splitRow {params : Params} {front rest : List V} (ready : Ready r params w)
    (array : TemporalBoundary.Dense.Table r.prior w i (front ++ rest)) :
    ∃ j t, Split r i front rest w j t ∧ TemporalBoundary.Dense.Table r.prior t j rest ∧ w.extendsHeap t := by
  obtain ⟨m,start⟩ := TemporalBoundary.Dense.opened ready.methods array
  obtain ⟨u,first,ex⟩ := take (r := r) (array.keep start.kept)
    (left := front) (right := rest) List.drop_zero
  have fits := array.fits
  rw [List.length_append] at fits
  have small := Nat.le_trans (Nat.le_add_left rest.length front.length) fits
  have wu := World.append start.kept ex
  obtain ⟨v,steps,uv⟩ := collectRest (r := r) (acc := []) (array.keep wu)
    (k := front.length) List.drop_left (by rw [List.length_nil,Nat.zero_add];exact small)
  obtain ⟨j,t,build⟩ := TemporalBoundary.Dense.build r.prior v small
  exact ⟨j,t,⟨m,u,v,start,first,rfl,steps,build⟩,build.2.1,World.append wu (World.append uv build.2.2)⟩

end JsProof.Test262.TemporalMatrix
