import Test262SmMethodYieldSlot
import Test262SmTargetCallRounds
import ObjectArrayIndex
import Test262NumberText

/-!
A generated method spelling is obtained by concatenating two parsed strings with a canonical decimal literal. Reuse ordinary property creation and array index injectivity. Loop steps are exact binary64 guard and increment operations. No thousand-element proof term is needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmTargetCall (Rounds)
open Arrays (maxLength)
namespace Generated

def stem : Text := ascii "foo"
def label (i : Nat) := stem ++ NumberText.digits i
def name (i : Nat) := Key.string (label i)
def finalName := key "bar"

def render (x : Values.Number) := (Arrays.asLength x).map NumberText.digits

theorem decimal {i : Nat} (small : i < maxLength) :
    render (.ofNat i) = some (NumberText.digits i) ∧
      (Key.string (NumberText.digits i)).IsArrayIndex i := by
  refine ⟨?_,(Key.arrayIndex_iff _ _).mp (Arrays.indexKey_parses small)⟩
  rw [render,Arrays.asLength_natural (Nat.le_of_lt small)]
  rfl

theorem distinct {i j : Nat} (a : i < maxLength) (b : j < maxLength)
    (same : name i = name j) : i = j := by
  have raw : stem ++ NumberText.digits i = stem ++ NumberText.digits j := Key.string.inj same
  exact Arrays.indexKey_injective a b (congrArg Key.string (List.append_cancel_left raw))

theorem final_distinct (i : Nat) : finalName ≠ name i := by
  intro same
  have e := Key.string.inj same
  have bad : (98 : Nat) = 102 := (List.cons.inj e).1
  cases bad

def literalStart := ascii "({"
def left := ascii "['foo' + "
def right := ascii "]() {return 'ok';}, "
def tail := ascii "['bar']() {return 'all ok'}});"

def append (s : Text) (ds : Text) := s ++ (left ++ ds ++ right)
def code : Nat → Text
  | 0 => literalStart
  | i+1 => append (code i) (NumberText.digits i)

def Emit (i : Nat) (s t : Text) :=
  ∃ digits, render (.ofNat i) = some digits ∧ t = append s digits

-- Consume the exact new fragment. An IsArrayIndex witness ensures the
-- inserted literal is a single canonical decimal token with this value.
inductive Fragments : Nat → Text → Prop
  | empty : Fragments 0 literalStart
  | add : Fragments i s → (Key.string ds).IsArrayIndex i →
      Fragments (i+1) (append s ds)

def literal (n : Nat) := code n ++ tail
def Literal (n : Nat) (s : Text) := ∃ pre, Fragments n pre ∧ s = pre ++ tail

theorem formed {n} (small : n ≤ maxLength) : Literal n (literal n) := by
  refine ⟨code n,?_,rfl⟩
  induction n with
  | zero => exact .empty
  | succ n ih =>
    exact .add (ih (Nat.le_of_succ_le small)) (decimal (i:=n) small).2

theorem rounds {α : Type} {f : Nat → α → α → Prop} (s : Nat → α)
    (n : Nat) (valid : n ≤ maxLength) (ok : ∀ i, i < n → f i (s i) (s (i+1))) :
    Rounds n f 0 n (s 0) (s n) := by
  have safe := Nat.le_trans valid (by decide : maxLength ≤ 2^53)
  suffices ∀ k i, i+k = n → Rounds n f i k (s i) (s n) from this n 0 (Nat.zero_add _)
  intro k
  induction k with
  | zero =>
    intro i eq
    have same : i = n := eq
    rw [same]
    exact .stop ((Values.Number.natural_lt safe safe).trans (decide_eq_false (Nat.lt_irrefl _)))
  | succ k ih =>
    intro i eq
    have add : i+1+k = n := by
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact eq
    have live : i < n := add ▸ Nat.le_add_right _ _
    exact .step (SmClassLoop.advance live safe) (ok i live) (ih _ add)

theorem emitted {n} (limit : n ≤ maxLength) :
    Rounds n Emit 0 n literalStart (code n) := by
  apply rounds (f:=Emit) code n limit
  intro i live
  exact ⟨_,(decimal (Nat.lt_of_lt_of_le live limit)).1,rfl⟩

def base : Object := {prototype:=some 0}
def cell (id : Nat) := Objects.Descriptor.fresh (.object (id+5))
def table : Nat → Object
  | 0 => base
  | i+1 => (table i).put (name i) (cell i)

theorem indexed {i n : Nat} (small : i < maxLength) (limit : n ≤ maxLength) :
    (table n).own (name i) = if i < n then some (cell i) else none := by
  induction n with
  | zero => rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
  | succ n ih =>
    rw [table]
    by_cases same : i = n
    · cases same
      rw [Object.own_put,ite_eq_left (Nat.lt_succ_self _)]
    · have diff : name i ≠ name n := fun e => same (distinct small limit e)
      rw [Object.own_put_other _ diff,ih (Nat.le_of_succ_le limit)]
      by_cases live : i < n
      · rw [ite_eq_left live,ite_eq_left (Nat.lt_succ_of_lt live)]
      · rw [ite_eq_right live,ite_eq_right]
        exact fun lt => live (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) same)

theorem free (n : Nat) : (table n).own finalName = none ∧ (table n).extensible = true := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [table,Object.own_put_other _ (final_distinct n)]
    exact ih

def finishTable (n : Nat) := (table n).put finalName (cell n)

theorem applied {i : Nat} (small : i < maxLength) :
    Objects.Properties.Applied (table i) (name i) (.full (cell i)) (table (i+1)) := by
  have miss := indexed small (Nat.le_of_lt small)
  rw [ite_eq_right (Nat.lt_irrefl _)] at miss
  exact Objects.Properties.define_iff.mp ((Objects.Properties.create_iff miss).mpr
    ⟨rfl,(free i).2,rfl⟩)

theorem last (n : Nat) :
    Objects.Properties.Applied (table n) finalName (.full (cell n)) (finishTable n) :=
  Objects.Properties.define_iff.mp ((Objects.Properties.create_iff (free n).1).mpr
    ⟨rfl,(free n).2,rfl⟩)

end Generated

end JsProof.Test262.SmMethodLiteral
