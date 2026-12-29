import Test262TemporalMatrixVisit
import ObjectArrayWrite

/-!
A rest binding grows a private dense array one element at a time.
The actual element write, including length and descriptor creation,
equals construction from the enlarged list of values.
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

theorem putFresh (o : Object) (k : Key) (d : Descriptor) (miss : o.own k = none) :
    o.put k d = {o with properties := o.properties ++ [(k,d)]} := by
  obtain ⟨p,e,ps⟩ := o
  have push (xs : List (Key × Descriptor)) (free : ({properties := xs} : Object).own k = none) :
      (({properties := xs} : Object).put k d).properties = xs ++ [(k,d)] := by
    induction xs with
    | nil => rfl
    | cons pair xs ih =>
      obtain ⟨q,v⟩ := pair
      let base : Object := {properties := xs}
      change (if k = q then some v else base.own k) = none at free
      change (if k = q then (q,d)::xs else (q,v)::(base.put k d).properties) =
        (q,v)::(xs ++ [(k,d)])
      by_cases same : k = q
      · rw [ite_eq_left same] at free;contradiction
      · rw [ite_eq_right same] at free
        rw [ite_eq_right same]
        exact congrArg (List.cons (q,v)) (ih free)
  exact congrArg (Object.mk p e) (push ps miss)

theorem longer (n : Nat) (xs : List V) (v : V) :
    cells n ((xs ++ [v]).map some) =
      cells n (xs.map some) ++ [(indexKey (n+xs.length),.fresh v)] := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.map_cons,cells,ih,List.map_cons,cells,List.cons_append,
      List.length_cons,Nat.succ_add,Nat.add_succ]
    rfl

theorem beyondEnd (xs : List V) : slot (xs.map some) xs.length = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem extend (proto : Option ObjectId) (xs : List V) (v : V) (small : xs.length < maxLength) :
    writeElement (buffer proto xs) xs.length true (indexKey xs.length) v =
      (true,buffer proto (xs ++ [v])) := by
  have len : (xs.map some).length ≤ maxLength := by rw [List.length_map];exact Nat.le_of_lt small
  have missing : (buffer proto xs).own (indexKey xs.length) = none := by
    rw [buffer,build_slot _ _ len small,beyondEnd];rfl
  have fresh : (buffer proto xs).replacement (indexKey xs.length) v = some (.fresh v) := by
    rw [Object.replacement,missing];rfl
  rw [write_extend (indexKey_parses small) (Nat.le_refl _) fresh,putFresh _ _ _ missing]
  unfold buffer build
  rw [List.length_append,List.length_singleton,longer,Nat.zero_add]
  rfl

end JsProof.Test262.TemporalMatrix
