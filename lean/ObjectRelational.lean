import ObjectCompound
import ObjectExoticPrimitive

/-!
ECMA-262 2025 §§7.2.12 and 13.10.1. LeftFirst controls conversion
order in IsLessThan. All four source operators convert the source left
operand first, including when the primitive comparison is reversed.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Relational

inductive Op where
  | lt | gt | le | ge
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Compare := Value → Value → Option (Completion (Option Bool))

def Op.reverse : Op → Bool
  | .gt | .le => true
  | .lt | .ge => false

def Op.accept (op : Op) : Option Bool → Bool
  | none => false
  | some b => match op with
    | .lt | .gt => b
    | .le | .ge => !b

theorem unordered (op : Op) : op.accept none = false := rfl

variable {S : Type} (ops : Conversion.Operations S) (sym : SymbolId)
  (cmp : Compare) (op : Op)

def finish (h : Heap S) (x y : Value) : Option (Outcome S Bool) :=
  let less := if op.reverse then cmp y x else cmp x y
  less.map fun v => (v.map op.accept,h)

def run (h : Heap S) (x y : Value) : Option (Outcome S Bool) :=
  Compound.chain (Conversion.Exotic.run ops sym h (some .number) x) fun a t =>
    Compound.chain (Conversion.Exotic.run ops sym t (some .number) y) fun b u =>
      finish cmp op u a b

abbrev Read (h : Heap S) (x : Value) :=
  Conversion.Exotic.Converts ops sym h (some .number) x

inductive Evaluates (h : Heap S) (x y : Value) : Outcome S Bool → Prop where
  | leftError : Read ops sym h x (.typeError,t) →
      Evaluates h x y (.typeError,t)
  | leftThrow : Read ops sym h x (.throwValue e,t) →
      Evaluates h x y (.throwValue e,t)
  | rightError : Read ops sym h x (.normal a,t) → Read ops sym t y (.typeError,u) →
      Evaluates h x y (.typeError,u)
  | rightThrow : Read ops sym h x (.normal a,t) → Read ops sym t y (.throwValue e,u) →
      Evaluates h x y (.throwValue e,u)
  | values : Read ops sym h x (.normal a,t) → Read ops sym t y (.normal b,u) →
      finish cmp op u a b = some out → Evaluates h x y out

variable {ops sym cmp op} {h t u : Heap S} {x y a b : Value} {out : Outcome S Bool}

theorem run_iff : run ops sym cmp op h x y = some out ↔
    Evaluates ops sym cmp op h x y out := by
  constructor
  · intro ok
    unfold run at ok
    cases l : Conversion.Exotic.run ops sym h (some .number) x with
    | none => rw [l] at ok; cases ok
    | some p =>
      obtain ⟨c,t⟩ := p
      rw [l] at ok
      have left := Conversion.Exotic.run_iff.mp l
      cases c with
      | typeError => cases ok; exact .leftError left
      | throwValue v => cases ok; exact .leftThrow left
      | normal a =>
        change Compound.chain (Conversion.Exotic.run ops sym t (some .number) y) _ = _ at ok
        cases r : Conversion.Exotic.run ops sym t (some .number) y with
        | none => rw [r] at ok; cases ok
        | some q =>
          obtain ⟨d,u⟩ := q
          rw [r] at ok
          have right := Conversion.Exotic.run_iff.mp r
          cases d with
          | typeError => cases ok; exact .rightError left right
          | throwValue v => cases ok; exact .rightThrow left right
          | normal b => exact .values left right ok
  · intro flow
    unfold run
    cases flow with
    | leftError l | leftThrow l => rw [Conversion.Exotic.run_iff.mpr l]; rfl
    | rightError l r | rightThrow l r | values l r _ =>
      rw [Conversion.Exotic.run_iff.mpr l]
      simp only [Compound.chain,Option.bind_some,Outcome.bind,Conversion.Exotic.run_iff.mpr r]
      <;> first | rfl | assumption

theorem ordered (ok : run ops sym cmp op h x y = some (.normal answer,u)) :
    ∃ a t b, Read ops sym h x (.normal a,t) ∧ Read ops sym t y (.normal b,u) ∧
      finish cmp op u a b = some (.normal answer,u) := by
  cases run_iff.mp ok with
  | @values a t b v _ l r endStep =>
    have eq : v = u := by
      unfold finish at endStep
      cases evaluated : (if op.reverse then cmp b a else cmp a b) with
      | none => rw [evaluated] at endStep; cases endStep
      | some c =>
        rw [evaluated] at endStep
        have same : (c.map op.accept,v) = (.normal answer,u) := Option.some.inj endStep
        exact congrArg Prod.snd same
    subst v
    exact ⟨a,t,b,l,r,endStep⟩

theorem greater (left : Read ops sym h x (.normal a,t)) (right : Read ops sym t y (.normal b,u))
    (ok : cmp b a = some (.normal result)) :
    run ops sym cmp .gt h x y = some (.normal (Op.gt.accept result),u) := by
  apply run_iff.mpr
  refine .values left right ?_
  change (cmp b a).map _ = _
  rw [ok]
  rfl

end JsProof.Objects.Relational
