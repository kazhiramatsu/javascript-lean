import Test262SmClassNamesProtected

/-!
Emit and consume exact direct eval fragments. The decimal syntax, all definitions and both numeric loops follow by induction up to maxLength. Fresh own keys shadow any properties inherited from the poisoned prototype.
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

namespace Eval
open SmTargetCall (Rounds)
open SmMethodLiteral.Generated (literalStart left finalName distinct decimal render final_distinct rounds)
open Arrays (maxLength)
def right := ascii "]: 'ok', "
def tail := ascii "['bar']: 'ok'});"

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


def base : Object := {prototype:=some 0}
def cell (_id : Nat) := Objects.Descriptor.fresh (str "ok")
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



def final (n : Nat) := Protected.empty.setNode Protected.target (finishTable n)

def check (k : Key) (h : Store) := Get Protected.trap h Protected.target k
  (.object Protected.target) 4 (.normal (str "ok"),h)

theorem reads {n i : Nat} (small : n ≤ maxLength) (hit : i < n) :
    check (name i) (final n) := by
  have keySeen := indexed (Nat.lt_of_lt_of_le hit small) small
  rw [ite_eq_left hit] at keySeen
  have cellSeen : (finishTable n).own (name i) = some (cell i) := by
    rw [finishTable,Object.own_put_other _ (Ne.symm (final_distinct i))]
    exact keySeen
  exact ⟨_,.own (show (final n).node Protected.target = some (finishTable n) from rfl) cellSeen,.data⟩

def Check (i : Nat) (h u : Store) := check (name i) h ∧ h = u

structure Finished (n : Nat) : Prop where
  generated : Rounds n Emit 0 n literalStart (code n)
  source : Literal n (literal n)
  defines : Rounds n (fun i before after => Objects.Properties.Applied before
    (name i) (.full (.fresh (str "ok"))) after) 0 n base (table n)
  closing : Objects.Properties.Applied (table n) finalName (.full (.fresh (str "ok"))) (finishTable n)
  loop : Rounds n Check 0 n (final n) (final n)
  every : ∀ i, i < n → check (name i) (final n)
  bar : check finalName (final n)

theorem finished {n : Nat} (limit : n ≤ maxLength) : Finished n := by
  exact ⟨rounds (f:=Emit) code n limit (fun _ small =>
      ⟨_,(decimal (Nat.lt_of_lt_of_le small limit)).1,rfl⟩),formed limit,
    rounds (f:=fun i before after => Objects.Properties.Applied before
      (name i) (.full (.fresh (str "ok"))) after) table n limit
      (fun _ small => applied (Nat.lt_of_lt_of_le small limit)),
    last n,rounds (f:=Check) (fun _ => final n) n limit (fun _ hit => ⟨reads limit hit,rfl⟩),
    fun _ hit => reads limit hit,⟨_,.own
      (show (final n).node Protected.target = some (finishTable n) from rfl)
      (Object.own_put _ _ _),.data⟩⟩

end Eval

end JsProof.Test262.SmClassNames
