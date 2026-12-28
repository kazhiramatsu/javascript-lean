import Test262ClassicForInput

/-!
The body either executes an assignment followed by an empty
unlabelled break or performs a numeric post-increment. All successful
checks require exactly one loop-head test. An always-truthy counter
test yields an unbounded execution rather than a successful assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)
open JsProof.Values (Datum Text Number)
open JsProof.Objects (Object Heap)
open GeneratorMeta (ascii)

inductive Block where
  | breakOnEntry
  | counter (expected : Nat)
  deriving Lean.ToExpr

structure Program where
  input : Input
  block : Block
  deriving Lean.ToExpr

structure Frame where
  operand : Objects.Value
  heap : Store
  i : Option Nat := none
  flag : Bool := false
  count : Nat := 0
  deriving DecidableEq

def before (v : Objects.Value) (h : Store) : Frame := {operand := v,heap := h}
def started (v : Objects.Value) (h : Store) : Frame := {before v h with i := some 0}

/-- All counter paths start at +0. At 2^53 the mathematical successor
is exactly halfway to the next representable value, and rounds back
to 2^53. Positive certificates below never need to increment. -/
def successor (n : Nat) : Nat := if n < 2^53 then n+1 else n

theorem midpoint : Number.ofNat (2^53 + 1) = Number.ofNat (2^53) := by rfl

def assign (s : Frame) : Exit × Frame :=
  ((Exit.stop none none).fill (some (.bool true)),{s with flag := true})

def bump (s : Frame) : Exit × Frame :=
  (.normal (some (.num s.count)),{s with count := successor s.count})

def machine (b : Block) : Loop Frame where
  init s := (.ok (),{s with i := some 0})
  copy := skip
  test s := (.ok s.operand,s)
  body := match b with
    | .breakOnEntry => assign
    | .counter _ => bump
  increment := skip

def quiet (v : Objects.Value) (h : Store) : Final Frame :=
  ⟨.test,.normal (some .undef),started v h⟩

def hit (v : Objects.Value) (h : Store) : Final Frame :=
  ⟨.body,.stop none (some (.bool true)),{started v h with flag := true}⟩

theorem prepare (b : Block) (v : Objects.Value) (h : Store) :
    Begin (machine b) (before v h) (.more .undef (started v h)) :=
  begin_iff.mp rfl

theorem skipped {v h} (b : Block) (no : truthy v = false) :
    Execution (machine b) [] 1 (before v h) (quiet v h) :=
  false_guard (prepare b v h) rfl no

theorem single {v h} (yes : truthy v = true) :
    Execution (machine .breakOnEntry) [] 1 (before v h) (hit v h) :=
  early (prepare .breakOnEntry v h) rfl yes rfl rfl

theorem always_bump (expected : Nat) :
    Productive (machine (.counter expected)) [] (fun s => truthy s.operand = true) := by
  intro s ok v
  exact ⟨_,_,.loop rfl ok rfl rfl rfl rfl,ok⟩

theorem no_limit {v h n r} (expected : Nat) (yes : truthy v = true) :
    ¬ Execution (machine (.counter expected)) [] n (before v h) r :=
  (always_bump expected).no_exit (prepare _ v h) yes

theorem exact_one {b v h n r} (ok : Execution (machine b) [] n (before v h) r) :
    n = 1 ∧ (if truthy v then r = hit v h else r = quiet v h) := by
  cases t : truthy v with
  | false => exact ok.deterministic (skipped b t)
  | true =>
    cases b with
    | breakOnEntry => exact ok.deterministic (single t)
    | counter expected => exact False.elim (no_limit expected t ok)

end JsProof.Test262.ClassicFor
