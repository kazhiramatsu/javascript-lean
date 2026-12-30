import Test262SmSuperOnceCall

/-!
Control flow for lexical this, direct and counted repeated super, and an empty catch. The lexical probe runs before the first construction. The loop aborts in iteration one, and catch resumes with the original object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOnce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

def early (h : Store) (a : World) :=
  TargetSuper.value ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) ∧
  Checked .reference a (next .reference a)

def caught (a : World) :=
  TryFlow.Execution (.undef : V) (SmIntrinsicError.raise .reference)
    (some (fun _ => TryFlow.empty)) none a (.normal (some .undef),next .reference a)

theorem caught_here (a : World) : caught a :=
  TryFlow.caught (x:=Objects.Value.object a.nodes.length) (t:=next .reference a)
    (e:=.normal none) rfl rfl

-- Only when the first test and the second test hold can the loop
-- produce this ReferenceError. No increment follows the second call.
structure Loop (n : Nat) : Prop where
  first : SmClassLoop.Advance 0 n
  second : SmClassLoop.Advance 1 n
  exactBound : n ≤ 2^53

def enough (n : Nat) := decide (1 < n) && decide (n ≤ 2^53)

theorem enough_iff {n} : enough n = true ↔ Loop n := by
  constructor
  · intro ok
    obtain ⟨two,small⟩ := Bool.and_eq_true_iff.mp ok
    have bound := of_decide_eq_true small
    have lt := of_decide_eq_true two
    exact ⟨SmClassLoop.advance (Nat.le_trans (by decide : 1 ≤ 2) lt) bound,
      SmClassLoop.advance lt bound,bound⟩
  · intro ok
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok.second.before,decide_eq_true ok.exactBound⟩

def checkRead (h : Store) (i expected : Nat) := observe h i propKey (num expected)

def finishDuplicate (fn base value : Nat) (h : Store) (i : Nat) (test : Test) :
    Option Store := do
  match test with
  | .before n m =>
    guard (checkRead h i n && checkRead h i m)
    pure h
  | .twice => duplicate fn base value h i
  | .loop n =>
    guard (enough n)
    duplicate fn base value h i
  | .caught n =>
    let u ← duplicate fn base value h i
    guard (checkRead u i n)
    pure u

def Continuation (fn base value : Nat) (h : Store) (i : Nat) (a : World) (u : Store) :
    Test → Prop
  | .before n m => Observed h i propKey (num n) ∧ Observed h i propKey (num m) ∧ u = h
  | .twice => Repeated fn base value h i u ∧ Checked .reference a (next .reference a)
  | .loop n => Loop n ∧ Repeated fn base value h i u ∧ Checked .reference a (next .reference a)
  | .caught n => Repeated fn base value h i u ∧ caught a ∧ Observed u i propKey (num n)

theorem finish_iff {fn base value h i u test a} (ok : Ready a) :
    finishDuplicate fn base value h i test = some u ↔ Continuation fn base value h i a u test := by
  cases test with
  | before n m =>
    constructor
    · intro good
      obtain ⟨_,hit,done⟩ := unpack good
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (guarded hit)
      cases done
      exact ⟨observed_iff.mp left,observed_iff.mp right,rfl⟩
    · rintro ⟨left,right,rfl⟩
      refine repack (x:=()) ?_ rfl
      rw [checkRead,observed_iff.mpr left,checkRead,observed_iff.mpr right];rfl
  | twice =>
    exact ⟨fun d => ⟨duplicate_iff.mp d,ok.checked _⟩,fun d => duplicate_iff.mpr d.1⟩
  | loop n =>
    constructor
    · intro good
      obtain ⟨_,hit,done⟩ := unpack good
      exact ⟨enough_iff.mp (guarded hit),duplicate_iff.mp done,ok.checked _⟩
    · rintro ⟨looped,twice,_⟩
      refine repack (x:=()) ?_ (duplicate_iff.mpr twice)
      rw [enough_iff.mpr looped];rfl
  | caught n =>
    constructor
    · intro good
      obtain ⟨_,twice,hit⟩ := unpack good
      obtain ⟨_,read,done⟩ := unpack hit
      cases done
      exact ⟨duplicate_iff.mp twice,caught_here _,observed_iff.mp (guarded read)⟩
    · rintro ⟨twice,_,read⟩
      refine repack (duplicate_iff.mpr twice) ?_
      refine repack (x:=()) ?_ rfl
      rw [checkRead,observed_iff.mpr read];rfl

def start (fn base value : Nat) (h : Store) (test : Test) : Option Store := do
  let (i,t) ← attempt fn base value ⟨h,none⟩
  finishDuplicate fn base value t i test

inductive Begin (a : World) (h : Store) : Test → Prop
  | before : early h a → Begin a h (.before left right)
  | twice : Begin a h .twice
  | loop : Loop n → Begin a h (.loop n)
  | caught : Begin a h (.caught m)

structure Body (fn base value : Nat) (a : World) (h u : Store) (test : Test) : Prop where
  enter : Begin a h test
  rest : ∃ i t, Prepared fn base value ⟨h,none⟩ i t ∧ Continuation fn base value t i a u test

theorem start_iff {fn base value h u test a} (ok : Ready a) :
    start fn base value h test = some u ↔ Body fn base value a h u test := by
  constructor
  · intro good
    obtain ⟨⟨i,t⟩,hit,done⟩ := unpack good
    have tail := (finish_iff ok).mp done
    refine ⟨?_,i,t,attempt_iff.mp hit,tail⟩
    cases test with
    | before => exact .before ⟨rfl,ok.checked _⟩
    | twice => exact .twice
    | loop => exact .loop tail.1
    | caught => exact .caught
  · intro happened
    obtain ⟨_,_,hit,rest⟩ := happened.rest
    exact repack (attempt_iff.mpr hit) ((finish_iff ok).mpr rest)

end JsProof.Test262.SmSuperOnce
