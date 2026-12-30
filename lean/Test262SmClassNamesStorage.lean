import Test262SmClassNamesProtected
import ObjectArrayWrite

/-!
Three array assignments create three independent ordinary objects. Index writes extend the receiver and occur only after ruling out inherited proxies or setters. The eight ordinary slots retain their values after adding a distant index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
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

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open SmTargetCall (Rounds)
open Assign (indexKey lengthKey)
namespace Storage

def initial := ((Protected.installed.allocate (Arrays.build (some 0) 0 [])).2.allocate
  (Arrays.build (some 8) 0 [])).2
def array : Nat → Object
  | 0 => Arrays.build (some 8) 0 []
  | i+1 => Arrays.withLength ((array i).put (indexKey i) (.fresh (.object (10+i)))) (i+1) true

def obj (i : Nat) := SmMethodYield.holder.put (name i) (.fresh (num i))
def heap : Nat → Store
  | 0 => initial
  | i+1 => ((heap i).allocate (obj i)).2.setNode 9 (array (i+1))

def Each (i : Nat) (h t : Store) :=
  h.node 9 = some (array i) ∧
  search h 9 (indexKey i) 3 = some none ∧
  Arrays.lengthOf (array i) = some (i,true) ∧
  Objects.Properties.Applied SmMethodYield.holder (name i) (.full (.fresh (num i))) (obj i) ∧
  h.node (10+i) = none ∧
  Arrays.writeElement (array i) i true (indexKey i) (.object (10+i)) = (true,array (i+1)) ∧
  t = (h.allocate (obj i)).2.setNode 9 (array (i+1))

theorem loop : Rounds 3 Each 0 3 initial (heap 3) := by
  refine .step (SmClassLoop.advance (by decide) (by decide)) (t:=heap 1)
    ⟨rfl,rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl,rfl⟩ ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (t:=heap 2)
    ⟨rfl,rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl,rfl⟩ ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (t:=heap 3)
    ⟨rfl,rfl,rfl,Objects.Properties.define_iff.mp rfl,rfl,rfl,rfl⟩ ?_
  exact .stop rfl

def Observed (i : Nat) :=
  Get Protected.trap (heap 3) 9 (indexKey i) (.object 9) 3 (.normal (.object (10+i)),heap 3) ∧
  Get Protected.trap (heap 3) (10+i) (name i) (.object (10+i)) 3 (.normal (num i),heap 3)

theorem result : Observed 0 ∧ Observed 1 ∧ Observed 2 ∧ (array 3).own lengthKey =
    some (Arrays.lengthDesc 3 true) :=
  ⟨⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,
    ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩,rfl⟩

-- The next initialization uses ordinary objects throughout. Numeric
-- names do not entail any exotic length update here.
def row : Nat → Object
  | 0 => SmMethodYield.holder
  | i+1 => (row i).put (indexKey (i+1)) (.fresh (num (i+1)))

def Entry (i : Nat) (a b : Object) :=
  (Values.Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074) ∧
  (indexKey (i+1)).IsArrayIndex (i+1) ∧
  Objects.Properties.Applied a (indexKey (i+1)) (.full (.fresh (num (i+1)))) b

theorem entries : Rounds 8 Entry 0 8 (row 0) (row 8) := by
  have a0 := SmClassLoop.advance (i:=0) (n:=8) (by decide) (by decide)
  refine .step a0 (t:=row 1) ⟨a0.sum,(SmMethodLiteral.Generated.decimal
    (i:=1) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a1 := SmClassLoop.advance (i:=1) (n:=8) (by decide) (by decide)
  refine .step a1 (t:=row 2) ⟨a1.sum,(SmMethodLiteral.Generated.decimal
    (i:=2) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a2 := SmClassLoop.advance (i:=2) (n:=8) (by decide) (by decide)
  refine .step a2 (t:=row 3) ⟨a2.sum,(SmMethodLiteral.Generated.decimal
    (i:=3) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a3 := SmClassLoop.advance (i:=3) (n:=8) (by decide) (by decide)
  refine .step a3 (t:=row 4) ⟨a3.sum,(SmMethodLiteral.Generated.decimal
    (i:=4) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a4 := SmClassLoop.advance (i:=4) (n:=8) (by decide) (by decide)
  refine .step a4 (t:=row 5) ⟨a4.sum,(SmMethodLiteral.Generated.decimal
    (i:=5) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a5 := SmClassLoop.advance (i:=5) (n:=8) (by decide) (by decide)
  refine .step a5 (t:=row 6) ⟨a5.sum,(SmMethodLiteral.Generated.decimal
    (i:=6) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a6 := SmClassLoop.advance (i:=6) (n:=8) (by decide) (by decide)
  refine .step a6 (t:=row 7) ⟨a6.sum,(SmMethodLiteral.Generated.decimal
    (i:=7) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  have a7 := SmClassLoop.advance (i:=7) (n:=8) (by decide) (by decide)
  refine .step a7 (t:=row 8) ⟨a7.sum,(SmMethodLiteral.Generated.decimal
    (i:=8) (by decide)).2,Objects.Properties.define_iff.mp rfl⟩ ?_
  exact .stop rfl

def page (o : Object) := Protected.empty.setNode Protected.target o
def extra := (row 8).put (indexKey 3000) (.fresh (num 2999))

def See (i : Nat) (h t : Store) :=
  Get Protected.trap h Protected.target (indexKey i) (.object Protected.target) 3 (.normal (num i),t)

theorem readEight {o : Object} (seen : ∀ i, 0 < i → i < 9 → o.own (indexKey i) =
    some (.fresh (num i))) :
    Rounds 9 See 1 8 (page o) (page o) := by
  have item (i : Nat) (a : 0 < i) (b : i < 9) : See i (page o) (page o) :=
    ⟨_,.own (show (page o).node Protected.target = some o from rfl) (seen i a b),.data⟩
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 1 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 2 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 3 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 4 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 5 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 6 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 7 (by decide) (by decide)) ?_
  refine .step (SmClassLoop.advance (by decide) (by decide)) (item 8 (by decide) (by decide)) ?_
  exact .stop rfl

theorem visible {i n : Nat} (pos : 0 < i) (lo : i ≤ n) (hi : n ≤ 8) :
    (row n).own (indexKey i) = some (.fresh (num i)) := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_trans pos lo))
  | succ n ih =>
    rw [row]
    rcases Nat.eq_or_lt_of_le lo with rfl|earlier
    · exact Object.own_put _ _ _
    · have sm : n+1 < Arrays.maxLength := Nat.lt_of_le_of_lt hi (by decide)
      have diff : indexKey i ≠ indexKey (n+1) :=
        fun eq => Nat.ne_of_lt earlier (Arrays.indexKey_injective (Nat.lt_trans earlier sm) sm eq)
      rw [Object.own_put_other _ diff]
      exact ih (Nat.le_of_lt_succ earlier) (Nat.le_of_succ_le hi)

theorem small : Rounds 9 See 1 8 (page (row 8)) (page (row 8)) :=
  readEight (fun _ a b => visible a (Nat.le_of_lt_succ b) (Nat.le_refl _))

theorem sparse :
    Objects.Properties.Applied (row 8) (indexKey 3000) (.full (.fresh (num 2999))) extra ∧
    Rounds 9 See 1 8 (page extra) (page extra) ∧
    Get Protected.trap (page extra) Protected.target (indexKey 3000) (.object Protected.target)
      3 (.normal (num 2999),page extra) := by
  refine ⟨Objects.Properties.define_iff.mp rfl,readEight ?_,get_iff.mpr rfl⟩
  intro i pos lt
  have a : i < 3000 := Nat.lt_trans lt (by decide)
  have diff : indexKey i ≠ indexKey 3000 := fun eq => Nat.ne_of_lt a
    (Arrays.indexKey_injective (Nat.lt_trans a (by decide)) (by decide) eq)
  rw [extra,Object.own_put_other _ diff]
  exact visible pos (Nat.le_of_lt_succ lt) (Nat.le_refl _)

end Storage

end JsProof.Test262.SmClassNames
