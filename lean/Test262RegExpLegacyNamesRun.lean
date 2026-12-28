import Test262RegExpLegacyNamesCall
import Test262RegExpGroupViewArrays

/-! compareArray(literal, matchResult) evaluates the literal first.
The helper then reads b before a, with a.length as the loop bound.
Our Pair stores the receiver read first and the receiver read second. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyNames
open Objects
open Values (Datum)
open StringScripts (World)
open RegExpGroupView (factory elements)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpExecArguments (read Saw)
open Assign (lengthKey)
open RegExpNameMatch (initial)

def compareResult (h : World) (xs : List Datum) (r : Request) : Option World := do
  let (a,u) ← Enumerate.create factory h (elements xs)
  let (b,t) ← call r u
  let pair : Pair := ⟨b,a⟩
  if xs.length ≤ Arrays.maxLength && compare t pair lengthKey &&
      read t a lengthKey (.number (.ofNat xs.length)) && loop t pair 0 xs.length then
    return t
  none

def ComparedResult (h : World) (xs : List Datum) (r : Request) (t : World) :=
  ∃ a u b, Enumerate.Created factory h (elements xs) a u ∧ Called r u b t ∧
    Compared t ⟨b,a⟩ lengthKey ∧ Saw t a lengthKey (.number (.ofNat xs.length)) ∧
    Iterated t ⟨b,a⟩ xs.length 0

theorem compared (ok : compareResult h xs r = some t) : ComparedResult h xs r t := by
  obtain ⟨⟨a,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,w⟩,matched,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    cases done
    obtain ⟨pre,each⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨first,size⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨small,both⟩ := Bool.and_eq_true_iff.mp first
    have count := RegExpExecArguments.saw size
    exact ⟨a,u,b,Enumerate.created made,called matched,RegExpArray.compared both,count,
      RegExpArray.iterated (of_decide_eq_true small) count (Nat.zero_add _) each⟩
  next => cases done

inductive Row where
  | truth (r : Request) (want : Bool)
  | array (xs : List Datum) (r : Request)
  deriving Lean.ToExpr

abbrev Program := List Row

def step (h : World) : Row → Option World
  | .truth r yes => test r h yes
  | .array xs r => compareResult h xs r

def Step (h : World) : Row → World → Prop
  | .truth r yes => Tested r h yes
  | .array xs r => ComparedResult h xs r

theorem stepped (ok : step h r = some z) : Step h r z := by
  cases r with
  | truth => exact tested ok
  | array => exact compared ok

def run : World → List Row → Option World
  | h,[] => some h
  | h,r :: rs => do run (← step h r) rs

inductive Ran : World → List Row → World → Prop where
  | done : Ran x [] x
  | next : Step x r y → Ran y rs z → Ran x (r::rs) z

theorem ran (ok : run x rs = some z) : Ran x rs z := by
  induction rs generalizing x with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨y,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped head) (ih rest)

def check (p : Program) := (run initial p).isSome

def Verified (p : Program) := ∃ z, Ran initial p z

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run initial p with
  | none => rw [hit] at ok;cases ok
  | some z => exact ⟨z,ran hit⟩

end JsProof.Test262.RegExpLegacyNames
