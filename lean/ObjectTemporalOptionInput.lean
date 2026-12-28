import ObjectTemporalOptions

/-!
The type gate for GetOptionsObject and the required arguments to
round and total. Bare strings are shorthand only for the latter two.
A failed gate calls no user hook, including on arbitrary symbols.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Options
open Values (Text)

inductive Parameter where
  | optional | roundTo | totalOf
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Argument where
  | empty
  | shorthand (key : Field) (value : Text)
  | object (i : ObjectId)
  deriving Repr, Lean.ToExpr

def parameter (p : Parameter) : Value → Completion Argument
  | .object i => .normal (.object i)
  | .primitive .undef =>
    match p with
    | .optional => .normal .empty
    | _ => .typeError
  | .primitive (.text x) =>
    match p with
    | .optional => .typeError
    | .roundTo => .normal (.shorthand .smallestUnit x)
    | .totalOf => .normal (.shorthand .unit x)
  | _ => .typeError

def resolve {S A : Type} (p : Parameter) (v : Value) (h : Heap S)
    (next : Argument → Heap S → Option (Outcome S A)) : Option (Outcome S A) :=
  match parameter p v with
  | .normal arg => next arg h
  | .typeError => some (.typeError,h)
  | .throwValue e => some (.throwValue e,h)

def acceptable (p : Parameter) : Value → Bool
  | .object _ => true
  | .primitive .undef => decide (p = .optional)
  | .primitive (.text _) => decide (p ≠ .optional)
  | _ => false

theorem rejects_iff (p : Parameter) (v : Value) :
    parameter p v = .typeError ↔ acceptable p v = false := by
  cases p <;> cases v <;> (try rename_i x; cases x <;> skip) <;>
    constructor <;> intro h <;> first | rfl | cases h

theorem type_gate {S : Type} {p : Parameter} {v : Value} (h : Heap S) :
    acceptable p v = false ↔
      ∀ (A : Type) (next : Argument → Heap S → Option (Outcome S A)),
        resolve p v h next = some (.typeError,h) := by
  rw [← rejects_iff]
  constructor
  · intro bad A next
    rw [resolve,bad]
  · intro never
    have stop := never Unit (fun _ _ => none)
    unfold resolve at stop
    split at stop <;> first | assumption | cases stop

theorem object_preserved (p : Parameter) (i : ObjectId) :
    parameter p (.object i) = .normal (.object i) := rfl

theorem symbol_rejected (p : Parameter) (i : SymbolId) :
    parameter p (.symbol i) = .typeError := rfl

theorem string_shorthand (x : Text) :
    parameter .optional (.primitive (.text x)) = .typeError ∧
    parameter .roundTo (.primitive (.text x)) = .normal (.shorthand .smallestUnit x) ∧
    parameter .totalOf (.primitive (.text x)) = .normal (.shorthand .unit x) :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.Options
