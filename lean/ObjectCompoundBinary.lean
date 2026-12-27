import ObjectCompoundOrder
import ObjectExoticPrimitive

/-!
The left and right conversion order of ApplyStringOrNumericBinaryOperator.
For +, both default-hint conversions precede the string test and any
primitive ToNumeric. Other operators finish ToNumeric on the left first.
Pure primitive operations are parameters of this layer.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Compound
open Values

structure Arithmetic (S : Type) where
  conversion : Conversion.Operations S
  symbol : SymbolId
  numeric : Value → Option (Completion Value)
  compute : Binary → Value → Value → Option (Completion Value)

def Binary.hint : Binary → Option Conversion.Hint
  | .add => none
  | _ => some .number

variable {S : Type} (a : Arithmetic S) (op : Binary)

def afterPrimitive (h : Heap S) (v : Value) : Option (Outcome S Value) :=
  if op = .add then some (.normal v,h)
  else (a.numeric v).map fun result => (result,h)

def convert (h : Heap S) (v : Value) : Option (Outcome S Value) :=
  chain (Conversion.Exotic.run a.conversion a.symbol h op.hint v)
    fun primitive t => afterPrimitive a op t primitive

def calculate (h : Heap S) (left right : Value) : Option (Outcome S Value) :=
  chain (convert a op h left) fun x t =>
    chain (convert a op t right) fun y u =>
      (a.compute op x y).map fun result => (result,u)

inductive Converted (h : Heap S) (v : Value) : Outcome S Value → Prop where
  | failed : Conversion.Exotic.Converts a.conversion a.symbol h op.hint v (.typeError,t) →
      Converted h v (.typeError,t)
  | thrown : Conversion.Exotic.Converts a.conversion a.symbol h op.hint v (.throwValue e,t) →
      Converted h v (.throwValue e,t)
  | normal : Conversion.Exotic.Converts a.conversion a.symbol h op.hint v (.normal x,t) →
      afterPrimitive a op t x = some out → Converted h v out

inductive Calculated (h : Heap S) (left right : Value) : Outcome S Value → Prop where
  | leftError : Converted a op h left (.typeError,t) → Calculated h left right (.typeError,t)
  | leftThrow : Converted a op h left (.throwValue e,t) → Calculated h left right (.throwValue e,t)
  | rightError : Converted a op h left (.normal x,t) →
      Converted a op t right (.typeError,u) → Calculated h left right (.typeError,u)
  | rightThrow : Converted a op h left (.normal x,t) →
      Converted a op t right (.throwValue e,u) → Calculated h left right (.throwValue e,u)
  | done : Converted a op h left (.normal x,t) → Converted a op t right (.normal y,u) →
      a.compute op x y = some result → Calculated h left right (result,u)

variable {a op} {h t : Heap S} {v left right : Value} {out : Outcome S Value}

theorem convert_iff : convert a op h v = some out ↔ Converted a op h v out := by
  constructor
  · intro ok
    cases hit : Conversion.Exotic.run a.conversion a.symbol h op.hint v with
    | none => rw [convert,hit] at ok; cases ok
    | some pair =>
      rw [convert,hit] at ok
      obtain ⟨c,x⟩ := pair
      have proof := Conversion.Exotic.run_iff.mp hit
      cases c with
      | normal => exact .normal proof ok
      | throwValue => cases ok; exact .thrown proof
      | typeError => cases ok; exact .failed proof
  · intro pr
    cases pr with
    | failed bad | thrown bad => rw [convert,Conversion.Exotic.run_iff.mpr bad]; rfl
    | normal hit rest => rw [convert,Conversion.Exotic.run_iff.mpr hit]; exact rest

theorem calculate_iff :
    calculate a op h left right = some out ↔ Calculated a op h left right out := by
  constructor
  · intro ok
    rw [calculate] at ok
    cases lhs : convert a op h left with
    | none => rw [lhs] at ok; cases ok
    | some pair =>
      rw [lhs] at ok
      obtain ⟨c,x⟩ := pair
      have l := convert_iff.mp lhs
      cases c with
      | typeError => cases ok; exact .leftError l
      | throwValue => cases ok; exact .leftThrow l
      | normal v =>
        dsimp only [chain, Option.bind, Outcome.bind] at ok
        cases rhs : convert a op x right with
        | none => rw [rhs] at ok; cases ok
        | some other =>
          rw [rhs] at ok
          obtain ⟨d,y⟩ := other
          have r := convert_iff.mp rhs
          cases d with
          | typeError => cases ok; exact .rightError l r
          | throwValue => cases ok; exact .rightThrow l r
          | normal w =>
            dsimp only [Option.bind,Outcome.bind] at ok
            cases result : a.compute op v w with
            | none => rw [result] at ok; cases ok
            | some z => rw [result] at ok; cases ok; exact .done l r result
  · intro proof
    cases proof with
    | leftThrow l | leftError l => rw [calculate,convert_iff.mpr l]; rfl
    | rightThrow l r | rightError l r =>
      rw [calculate,convert_iff.mpr l]
      dsimp only [chain,Option.bind,Outcome.bind]
      rw [convert_iff.mpr r]
    | done l r c =>
      rw [calculate,convert_iff.mpr l]
      dsimp only [chain,Option.bind,Outcome.bind]
      rw [convert_iff.mpr r]
      dsimp only [Option.bind,Outcome.bind]
      rw [c]; rfl

theorem successful_calculation {value : Value}
    (ok : calculate a op h left right = some (.normal value,t)) :
    ∃ x y u, Converted a op h left (.normal x,u) ∧
      Converted a op u right (.normal y,t) ∧ a.compute op x y = some (.normal value) := by
  cases calculate_iff.mp ok with
  | done l r c => exact ⟨_,_,_,l,r,c⟩

end JsProof.Objects.Compound
