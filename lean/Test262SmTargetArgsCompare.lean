import Test262SmTargetArgsWrite

/-!
Read the own length and each corresponding pair of properties, with a real final failed guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetArgs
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

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead current function step Active Rounds)
open Assign (indexKey lengthKey)
open Arguments (visible atIndex)

def lengthRead (xs : List V) :=
  Get deny (before xs) 1 lengthKey (.object 1) 1 (.normal (num xs.length),before xs)

def matched (xs : List V) (i : Nat) :=
  ∃ value, atIndex xs i = some value ∧
    Get deny (before xs) 1 (indexKey i) (.object 1) 1 (.normal value,before xs) ∧
    Get deny (before xs) 2 (indexKey i) (.object 2) 1 (.normal value,before xs)

theorem inside {xs : List V} (lt : i < xs.length) :
    ∃ x, atIndex xs i = some x := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i lt)
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem match_index {xs : List V} (size : xs.length < Arrays.maxLength)
    (lt : i < xs.length) : matched xs i := by
  obtain ⟨v,hit⟩ := inside lt
  have idx := Nat.lt_trans lt size
  have short : (xs.map some).length ≤ Arrays.maxLength := by
    rw [List.length_map]
    exact Nat.le_of_lt size
  have arg := Arguments.initial_index 0 xs i (Nat.le_of_lt size) idx
  have actual := Arrays.build_slot (some 0) xs.length short idx
  rw [hit] at arg
  rw [Arguments.actual_slot,hit] at actual
  exact ⟨v,hit,⟨_,.own (o:=visible 0 xs) rfl arg,.data⟩,
    ⟨_,.own (o:=image xs) rfl actual,.data⟩⟩

/-- A read-only argument view. The second object is the dense expected
array, projected to the keys inspected by this fragment. -/
structure Compared (expected xs : List V) : Prop where
  sameLength : expected.length = xs.length
  sameValues : ∀ i, i < xs.length → atIndex expected i = atIndex xs i
  created : Arrays.literal (some 0) (expected.map some) = some (image xs)
  length : lengthRead xs
  contentLength : Get deny (before xs) 2 lengthKey (.object 2) 1
    (.normal (num xs.length),before xs)
  loop : Rounds xs.length (fun i (_ _ : Unit) => lengthRead xs ∧ matched xs i)
    0 xs.length () ()
  endGuard : lengthRead xs

theorem Compared.inputs {expected xs} (ok : Compared expected xs) : expected = xs := by
  have exactList : ∀ a b : List V, a.length = b.length →
      (∀ i, i < b.length → atIndex a i = atIndex b i) → a = b := by
    intro a
    induction a with
    | nil =>
      intro b len _
      cases b with
      | nil => rfl
      | cons => cases len
    | cons x a ih =>
      intro b len agree
      cases b with
      | nil => cases len
      | cons y b =>
        have head : x = y := Option.some.inj (agree 0 (Nat.zero_lt_succ _))
        have tail := ih b (Nat.succ.inj len) (fun i hi => agree (i+1) (Nat.succ_lt_succ hi))
        rw [head,tail]
  exact exactList _ _ ok.sameLength ok.sameValues

theorem compare_iff {expected xs : List V} (size : xs.length < Arrays.maxLength) :
    expected = xs ↔ Compared expected xs := by
  refine ⟨?_,fun ok => ok.inputs⟩
  rintro rfl
  have len : lengthRead expected :=
    ⟨_,.own (o:=visible 0 expected) rfl (Arguments.initial_length ..),.data⟩
  have advance : ∀ i s, i < expected.length → s = () →
      ∃ t, (lengthRead expected ∧ matched expected i) ∧ t = () :=
    fun _ _ lt _ => ⟨(),⟨len,match_index size lt⟩,rfl⟩
  have small : expected.length ≤ 2^53 := Nat.le_trans (Nat.le_of_lt size)
    (show Arrays.maxLength ≤ 2^53 from by decide)
  obtain ⟨u,steps,hu⟩ := SmTargetCall.execute (effect:=fun i (_ _ : Unit) =>
    lengthRead expected ∧ matched expected i) small advance expected.length
      (Nat.zero_add _) (s:=()) rfl
  rw [hu] at steps
  refine ⟨rfl,fun _ _ => rfl,?_,len,⟨_,.own (o:=image expected) (d:=Arrays.lengthDesc expected.length true)
    rfl rfl,.data⟩,steps,len⟩
  rw [Arrays.literal,List.length_map,ite_eq_left (Nat.le_of_lt size)]
  rfl

end JsProof.Test262.SmTargetArgs
