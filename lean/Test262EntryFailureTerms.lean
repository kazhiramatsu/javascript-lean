import ObjectFromEntriesLaws
import Test262Descriptor
import ObjectToPrimitive

/-! Restricted one-iterator scripts for Object.fromEntries. The
iterator can fail before or after producing an entry. The test for a
particular error and the observation of return are kept separate. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open Objects
open Values (Text)

inductive Input where
  | nullish
  | text (s : Text)
  deriving Lean.ToExpr, Repr

def Input.value : Input → Objects.Value
  | .nullish => .primitive .null
  | .text s => .primitive (.text s)

inductive Entry where
  | primitive (x : Input)
  | firstThrows
  | secondThrows (key : Text)
  | convertThrows
  deriving Lean.ToExpr, Repr

inductive Next where
  | nullish
  | raises
  | primitive (x : Input)
  | badDone
  | badValue
  | pair (entry : Entry)
  deriving Lean.ToExpr, Repr

inductive Return where
  | mark
  | raises
  deriving Lean.ToExpr, Repr

inductive Expected where
  | typeError
  | custom
  deriving Lean.ToExpr, Repr, DecidableEq

structure Code where
  next : Next
  guarded : Bool
  onReturn : Return
  api : Option Text
  expected : Expected
  observed : Option Bool
  deriving Lean.ToExpr, Repr

inductive Event where
  | openIt | advance | done | value | first | second | convert | close
  deriving Lean.ToExpr, Repr, DecidableEq

structure State where
  advanced : Bool := false
  returned : Bool := false
  calls : Nat := 0
  events : List Event := []
  unsupported : Bool := false
  deriving Lean.ToExpr, Repr

abbrev Store := Heap State
abbrev Reply := Outcome State Objects.Value

def log (h : Store) (ev : Event) : Store :=
  { h with extra := { h.extra with events := ev :: h.extra.events } }

def unsupported (h : Store) : Reply :=
  (.typeError,{h with extra := {h.extra with unsupported := true}})

theorem log_preserves (h : Store) (ev : Event) :
    (log h ev).nodes = h.nodes ∧ (log h ev).extra.calls = h.extra.calls := ⟨rfl,rfl⟩

end JsProof.Test262.EntryFailure
