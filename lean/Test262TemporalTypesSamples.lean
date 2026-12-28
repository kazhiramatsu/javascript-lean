import Test262TemporalTypesArray

/-!
Evaluate the literal from left to right. Each Symbol() consumes a fresh
identifier from the input world. The type test is uniform in that supply.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type}
open Options (Parameter acceptable)

inductive Sample where
  | basic (d : Datum)
  | fresh
  deriving Lean.ToExpr

def realize (seed : SymbolId) : List Sample → List V
  | [] => []
  | .basic d::xs => .primitive d :: realize seed xs
  | .fresh::xs => .symbol seed :: realize (seed+1) xs

inductive Evaluate : World S → List Sample → List V → World S → Prop where
  | nil : Evaluate w [] [] w
  | basic {d xs} : Evaluate w xs vs t → Evaluate w (.basic d::xs) (.primitive d::vs) t
  | fresh {xs} : Evaluate {w with symbol := w.symbol+1} xs vs t →
      Evaluate w (.fresh::xs) (.symbol w.symbol::vs) t

theorem evaluate (w : World S) (xs : List Sample) :
    ∃ t, Evaluate w xs (realize w.symbol xs) t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.nil,World.unchanged _⟩
  | cons x xs ih =>
    cases x with
    | basic d =>
      obtain ⟨_,rest,e⟩ := ih w
      exact ⟨_,.basic rest,e⟩
    | fresh =>
      obtain ⟨_,rest,e⟩ := ih {w with symbol := w.symbol+1}
      exact ⟨_,.fresh rest,e⟩

theorem size (seed : SymbolId) (xs : List Sample) : (realize seed xs).length = xs.length := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => cases x <;> rw [realize,List.length_cons,ih,List.length_cons]

def wrong (p : Parameter) (x : V) := !acceptable p x

def excluded (p : Parameter) : Sample → Bool
  | .basic d => wrong p (.primitive d)
  | .fresh => true

theorem rejected (p : Parameter) (seed : SymbolId) (xs : List Sample) :
    (realize seed xs).all (wrong p) = xs.all (excluded p) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> rw [realize,List.all_cons,ih,List.all_cons] <;> rfl

theorem fails {p : Parameter} {x : V} (h : wrong p x = true) (w : World S) :
    ∀ (A : Type) (next : Options.Argument → Heap S → Option (Outcome S A)),
      Options.resolve p x w.heap next = some (.typeError,w.heap) :=
  (Options.type_gate w.heap).mp (Bool.not_eq_true' _ |>.mp h)

end JsProof.Test262.TemporalTypes
