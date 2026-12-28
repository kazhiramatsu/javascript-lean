import ObjectPostTestLoop
import Test262RegExpMatchLog
import Test262RegExpArrayCheck

/-! Capture zero is read only after push has been resolved. A successful
push updates the same array. Test its length after this write, including
the first iteration when the source bound is zero. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCollect
open Objects
open Values (Number Text)
open StringScripts (World getter)
open RegExpMatchOrder (Log cursor record Recorded recorded)
open RegExpExecArguments (read Saw saw)
open PostTest (Action)

inductive Exit where
  | missing
  | stopped

def append (l : Log) (h : World) (i : ObjectId) : Option World :=
  if l.lookup.check h then
    match StringMutation.read h i RegExpExec.zeroKey with
    | some (.primitive (.text x),t) => record l t x
    | _ => none
  else none

structure Appended (l : Log) (h : World) (i : ObjectId) (t : World) : Prop where
  method : l.lookup.Read h
  effect : ∃ x, Get getter h i RegExpExec.zeroKey (.object i) 3
      (.normal (.primitive (.text x)),h) ∧ Recorded l h x t
  size : cursor t = cursor h + 1

theorem appended (ok : append l h i = some t) : Appended l h i t := by
  unfold append at ok
  split at ok
  next ready =>
    split at ok
    next x u entry =>
      have frame := RegExpExecReuse.preserved entry
      subst u
      have event := recorded ok
      exact ⟨l.lookup.read ready,⟨x,StringMutation.read_iff.mp entry,event⟩,event.length⟩
    next => cases ok
  next => cases ok

def choose (b : Bool) : Action Exit := if b then .again else .exit .stopped

def condition (l : Log) (h : World) : Option Nat → Option (Action Exit)
  | none => some .again
  | some n =>
    if read h l.id Assign.lengthKey (.number (.ofNat (cursor h))) &&
        decide (cursor h ≤ 2^53 ∧ n ≤ 2^53) then
      some (choose ((Number.ofNat (cursor h)).lt (.ofNat n)))
    else none

def Tested (l : Log) (h : World) (bound : Option Nat) (a : Action Exit) : Prop :=
  match bound with
  | none => a = Action.again
  | some n =>
    Saw h l.id Assign.lengthKey (.number (.ofNat (cursor h))) ∧
    (Number.ofNat (cursor h)).lt (.ofNat n) = decide (cursor h < n) ∧
    a = choose (decide (cursor h < n))

theorem tested (ok : condition l h bound = some a) : Tested l h bound a := by
  cases bound with
  | none => cases ok;rfl
  | some n =>
    rw [condition] at ok
    split at ok
    next yes =>
      obtain ⟨observed,small⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨safe,limit⟩ := of_decide_eq_true small
      have lt := Number.natural_lt safe limit
      rw [lt] at ok
      exact ⟨saw observed,lt,(Option.some.inj ok).symm⟩
    next => cases ok

end JsProof.Test262.RegExpCollect
