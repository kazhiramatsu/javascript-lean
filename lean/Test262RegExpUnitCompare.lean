import Test262RegExpUnitNext
import Test262RegExpExecArgumentsObserve

/-! A compareIterator call consumes one request per validator plus one
final done result. Each matched result is observed through ordinary
reads of length, entry 0, index and input on the actual returned array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSteps
open Objects
open Values (Text)
open StringScripts (World)
open RegExpExec (Phase zeroKey)
open RegExpUnit (indexKey inputKey)
open RegExpExecArguments (read Saw saw)
open Strings.RegExpIteration (Match)

def checkMatch (h : World) (i : ObjectId) (x : Match) : Bool :=
  match x.entries with
  | [entry] =>
    (((decide (x.index ≤ ArraySearch.limit) &&
       read h i Assign.lengthKey (.number (.ofNat 1))) &&
       read h i zeroKey (.text entry)) &&
       read h i indexKey (.number (.ofNat x.index))) &&
       read h i inputKey (.text x.subject)
  | _ => false

structure Validated (h : World) (i : ObjectId) (x : Match) : Prop where
  bound : x.index ≤ ArraySearch.limit
  length : Saw h i Assign.lengthKey (.number (.ofNat 1))
  entry : ∃ text, x.entries = [text] ∧ Saw h i zeroKey (.text text)
  index : Saw h i indexKey (.number (.ofNat x.index))
  input : Saw h i inputKey (.text x.subject)

theorem validated (checked : checkMatch h i x = true) : Validated h i x := by
  unfold checkMatch at checked
  split at checked
  next text eq =>
    obtain ⟨a,input⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨b,index⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨c,entry⟩ := Bool.and_eq_true_iff.mp b
    obtain ⟨bound,len⟩ := Bool.and_eq_true_iff.mp c
    exact ⟨of_decide_eq_true bound,saw len,⟨text,eq,saw entry⟩,saw index,saw input⟩
  next => cases checked

def compare (q : RegExpMatchAll.Result) : Phase → World → List Match → Option World
  | phase,h,[] => do
    let r ← next q phase h
    if r.result = none then return r.heap
    none
  | phase,h,x :: xs => do
    let r ← next q phase h
    let some i := r.result | none
    if checkMatch r.heap i x then compare q r.phase r.heap xs else none

inductive Compared (q : RegExpMatchAll.Result) : Phase → World → List Match → World → Prop where
  | stop : Returned q phase h r → RegExpActions.Observed r none true →
      r.phase = .completed → Compared q phase h [] r.heap
  | more : Returned q phase h r → RegExpActions.Observed r (some i) false →
      Validated r.heap i x → Compared q r.phase r.heap xs t →
      Compared q phase h (x :: xs) t

theorem compared (ok : compare q phase h xs = some t) : Compared q phase h xs t := by
  induction xs generalizing phase h with
  | nil =>
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp ok
    have ran := returned step
    have observe := ran.observed
    split at rest
    next done =>
      cases rest
      rw [done] at observe
      exact .stop ran observe (by rw [ran.captured,done];rfl)
    next => cases rest
  | cons x xs ih =>
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp ok
    have ran := returned step
    have observe := ran.observed
    split at rest
    next i found =>
      rw [found] at observe
      split at rest
      next yes => exact .more ran observe (validated yes) (ih rest)
      next => cases rest
    next => cases rest

end JsProof.Test262.RegExpSteps
