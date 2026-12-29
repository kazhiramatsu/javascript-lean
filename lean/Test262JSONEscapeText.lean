import Test262JSONEscapeDictionary

/-! Pure projections of fresh dense arrays of strings. Each reversal
operates on the result of a distinct keys or values call. Joining uses
the empty separator. Concatenation and template substitutions stay in
the string domain, with no conversion hooks. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringEscapes
open Values (Text)
open JSONEscapeDictionary (Entries Dictionary record)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Column where
  values : Bool
  reverse : Bool
  deriving Repr, Lean.ToExpr

inductive Piece where
  | literal (text : Text)
  | column (kind : Column)
  deriving Repr, Lean.ToExpr

def column (xs : Entries) (c : Column) : Text :=
  let cells := if c.values then xs.map Prod.snd else xs.map Prod.fst
  (if c.reverse then cells.reverse else cells).flatten

def combine (xs : Entries) (parts : List Piece) : Text :=
  parts.flatMap fun
    | .literal text => text
    | .column c => column xs c

structure Program where
  entries : Entries
  key : List Piece
  text : List Piece
  count : Nat
  expected : List Piece
  deriving Repr, Lean.ToExpr

def args (p : Program) : JSONStringify.Args :=
  {value := record [(combine p.entries p.key,combine p.entries p.text)]}

def expected (p : Program) := combine p.entries p.expected

def produce (p : Program) (out : Text) : Option JSONStringRealm.State := do
  let h ← JSONEscapeDictionary.setup p.entries
  guard (decide (out.length ≤ 9007199254740991))
  JSONStringify.observe h (args p) (.same (some out))

def Produced (p : Program) (out : Text) : Prop :=
  ∃ h t, Dictionary p.entries h ∧ out.length ≤ 9007199254740991 ∧
    JSONStringify.Called h (args p) (.normal (some out),t)

theorem produced {p out} (ok : (produce p out).isSome = true) : Produced p out := by
  cases got : produce p out with
  | none => rw [got] at ok; cases ok
  | some t =>
    unfold produce at got
    obtain ⟨h,ready,got⟩ := bind_some_iff.mp got
    obtain ⟨_,bounded,got⟩ := bind_some_iff.mp got
    cases JSONStringify.observed got with
    | text call => exact ⟨h,t,JSONEscapeDictionary.obtained ready,of_decide_eq_true
        (acceptedGuard bounded),call⟩

end JsProof.Test262.JSONStringEscapes
