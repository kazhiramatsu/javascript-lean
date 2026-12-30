import ObjectIntlCollatorSortCall
import ObjectIntlCollatorSortPair

/-!
A finite primary-weight projection for data-dependent examples.
Each profile must separately establish agreement with these weights on
its own inputs. The table makes no claim about general Unicode collation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorData
open Values (Text Number)
open CollatorSort (Order beforeOrEqual)
open ArraySort (lex lex_total lex_trans)
set_option exponentiation.threshold 4096

inductive Weight where
  | latin | german | phone | secondary
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Ordinary German uses the base letter as primary. The phonebook model
expands the umlaut to vowel + e. A secondary distinction on the umlaut
allows either a tie or AE strictly before Ä for the two-item search. -/
def unit (w : Weight) (n : Nat) : Text :=
  if n = 196 || n = 246 then
    let vowel := if n = 196 then 97 else 111
    match w with
    | .latin => [n]
    | .german => [vowel]
    | .phone => [vowel,101]
    | .secondary => [vowel,101,776]
  else if 65 ≤ n ∧ n ≤ 90 then [n+32] else [n]

def projection (w : Weight) (s : Text) := s.flatMap (unit w)
def weak (w : Weight) (a b : Text) := lex (projection w a) (projection w b)
def score (w : Weight) (a b : Text) :=
  if weak w a b then
    if weak w b a then Number.ofNat 0 else Number.ofInt (-1)
  else Number.ofNat 1

theorem realizes (w a b) : beforeOrEqual (score w) a b = weak w a b := by
  rw [beforeOrEqual,score]
  cases weak w a b <;> cases weak w b a <;> rfl

theorem direction (w a b) : (score w a b).lt (Number.ofNat 0) =
    !beforeOrEqual (score w) b a := by
  rw [realizes,score]
  cases left : weak w a b <;> cases right : weak w b a
  · have one : weak w a b = true ∨ weak w b a = true := lex_total _ _
    rw [left,right] at one
    cases one <;> contradiction
  · rfl
  · rfl
  · rfl

def model (w : Weight) : Order where
  compare := score w
  numeric := by
    intro a b
    rw [score]
    cases weak w a b <;> cases weak w b a <;> rfl
  sign := direction w
  total := by
    intro x y
    rw [realizes,realizes]
    exact lex_total _ _
  trans := by
    intro x y z
    rw [realizes,realizes,realizes]
    exact lex_trans

def values (xs : List Text) := xs.map Compare.text

def Conforms (w : Weight) (xs : List Text) (o : Order) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, weak w x y = beforeOrEqual o.compare x y

theorem footprint {xs : List Text} {x} (m : x ∈ values xs) :
    ∃ t ∈ xs, x = Compare.text t := by
  induction xs with
  | nil => cases m
  | cons t ts ih =>
    cases m with
    | head => exact ⟨t,.head _,rfl⟩
    | tail _ m =>
      obtain ⟨u,mem,eq⟩ := ih m
      exact ⟨u,.tail _ mem,eq⟩

theorem agrees {w xs o} (hyp : Conforms w xs o) :
    CollatorSort.Agrees (model w) o (values xs) := by
  intro a u b v
  obtain ⟨x,m,rfl⟩ := footprint u
  obtain ⟨y,n,rfl⟩ := footprint v
  exact (realizes w x y).trans (hyp x m y n)

end JsProof.Objects.Intl.CollatorData
