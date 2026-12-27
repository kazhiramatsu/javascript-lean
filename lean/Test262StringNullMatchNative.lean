import Test262StringNullMatchArray

/-! Match checks the fresh expression's flags. Search reads lastIndex
both before and after the native exec. Neither the failing search nor
the array-producing search needs a reset or restoration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNullMatch
open Objects
open Values (Text Number)
open StringNullHook (ops text)
open Strings.Sticky (Pattern)
open Strings.FirstPattern (Executed Correct)

def ReadsZero (k : Kind) (h : StringScripts.World) :=
  Get (call k) h fresh index self 3 (.normal zero,h)

def Before (q : Text) : Kind → Prop
  | .matching =>
    RegExpFlags.Accessed (call .matching) StringFlags.accessor 3 (world .matching) fresh
      Strings.Protocol.flags (.normal (text []),world .matching) ∧
    Strings.toText (ops q none).strings (world .matching) (text []) =
      some (.normal [],world .matching) ∧ ([] : Text).contains 103 = false
  | .search => ReadsZero .search (world .search)

def After (s : Text) (out : Found) : Kind → Prop
  | .matching => True
  | .search => ReadsZero .search (afterResult .search s out) ∧
    Number.posZero.sameValue .posZero = true

theorem before (q : Text) (k : Kind) : Before q k := by
  cases k with
  | matching => exact ⟨RegExpFlags.access_iff.mp rfl,rfl,rfl⟩
  | search => exact get_iff.mpr rfl

theorem searchStable (s : Text) (out : Found) :
    ReadsZero .search (world .search) ∧ After s out .search := by
  cases out <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def Returned (k : Kind) (s : Text) : Found → Prop
  | .miss => afterResult k s .miss = world k
  | .hit i v => Produced k s i v ∧ ArraySearch.truncate (.ofNat i) = .natural i

structure Ran (k : Kind) (s q : Text) (p : Pattern) (out : Found) : Prop where
  setup : Created k s q
  compiled : StringSplit.Parser.pattern q = some p
  preflight : Before q k
  method : Get (call k) (world k) fresh StringNullHook.execKey self 3
    (.normal (.object StringNullHook.exec),world k)
  input : Strings.toText (ops q none).strings (world k) (text s) = some (.normal s,world k)
  cursor : ReadsZero k (world k)
  offset : ArraySearch.toLength (ArraySearch.truncate .posZero) = 0
  matcher : Executed p s out
  exact : Correct p s out
  result : Returned k s out
  restored : After s out k

theorem returned (k : Kind) (valid : Strings.allowed s = true) (matched : Executed p s out) :
    Returned k s out := by
  cases out with
  | miss => rfl
  | hit i v =>
    have bound := (Strings.FirstPattern.earliest matched).2.1
    have small := (Strings.allowed_iff.mp valid).2
    exact ⟨produced ..,ArraySearch.trunc_nat (Nat.le_trans bound
      (Nat.le_trans small (by decide)))⟩

theorem ran (k : Kind) (small : Strings.allowed s = true) (ok : Strings.allowed q = true)
    (compile : StringSplit.Parser.pattern q = some p) :
    Ran k s q p (Strings.FirstPattern.exec p s) := by
  have born := created k small ok
  have matched : Executed p s (Strings.FirstPattern.exec p s) := Strings.FirstPattern.exec_iff.mp rfl
  refine ⟨born,compile,before q k,?_,born.string,?_,?_,matched,matched.correct,
    returned k small matched,?_⟩
  · cases k <;> exact get_iff.mpr rfl
  · cases k <;> exact get_iff.mpr rfl
  · rw [ArraySearch.trunc_special.2.1]
    rfl
  · cases k with
    | matching => exact True.intro
    | search => exact (searchStable s _).2

theorem retained (k : Kind) (s : Text) (out : Found) :
    let finish := afterResult k s out
    finish.node StringNullHook.target = (base k).node StringNullHook.target ∧
    finish.node StringNullHook.convert = (base k).node StringNullHook.convert ∧
    finish.node StringNullHook.fail = (base k).node StringNullHook.fail ∧
    finish.node StringFlags.prototype = (base k).node StringFlags.prototype ∧
    finish.extra = (base k).extra := by
  cases k <;> cases out <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.StringNullMatch
