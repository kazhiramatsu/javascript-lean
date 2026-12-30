import ObjectIntlKeywordRun

/-!
Compile the parsed nested loops in source order. The expected values
come from the input tables or from the exact source expressions. Tags
formed by templates are concatenated here and parsed independently by make.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlKeyword
open Values Objects


open Intl.Keyword
open Intl.Options (ascii)
abbrev Lines := List (Text × Text)

inductive Program where
  | option (k : Intl.Keyword.Field) (pre : Text) (lines : Lines)
  | upper (k : Intl.Keyword.Field) (locales values : List Text)
  | aliases (pairs : Lines)
  | calendar (raw supplied display value : Text)
  | empty (k : Intl.Keyword.Field) (tags : List Text) (slot array : Text)
  | grid (k : Intl.Keyword.Field) (bases extensions : List Text)
  | alternatives (pairs : Lines)
  deriving Repr, Lean.ToExpr, DecidableEq

def concatenated (base : Text) (k : Intl.Keyword.Field) (value : Text) :=
  base ++ ascii "-u-" ++ ascii k.key ++ (45 :: value)

def optionRows (k : Intl.Keyword.Field) (pre : Text) (pair : Text × Text) : List Row :=
  [⟨k,ascii "en",.literal pair.1,.tag pair.2⟩,⟨k,pre,.literal pair.1,.tag pair.2⟩]

def aliasRows (x : Text × Text) : List Row :=
  [x.2,x.1].flatMap fun value =>
    [⟨.calendar,concatenated (ascii "en") .calendar value,.absent,.property x.2⟩,
      ⟨.calendar,ascii "en",.literal value,.property x.2⟩]

def alternativesRows (x : Text × Text) : List Row :=
  [⟨.collation,concatenated x.1 .collation x.2,.absent,.listed x.2⟩,
    ⟨.collation,x.1,.literal x.2,.listed x.2⟩]

def Program.rows : Program → List Row
  | .option k pre ps => ps.flatMap (optionRows k pre)
  | .aliases ps => ps.flatMap aliasRows
  | .calendar tag v out field => [⟨.calendar,tag,.literal v,.alias out field⟩]
  | .upper k tags vs => tags.flatMap fun tag =>
    vs.map fun v => ⟨k,tag,.upper v,.property v⟩
  | .empty k tags slot listed => tags.map fun tag => ⟨k,tag,.absent,.pair slot listed⟩
  | .grid k tags vs => tags.flatMap fun lang => vs.map fun v =>
    let tag := if k = .numbering ∧ v = [] then lang ++ ascii "-u-nu"
      else concatenated lang k v
    ⟨k,tag,.absent,.pair v v⟩
  | .alternatives ps => ps.flatMap alternativesRows

def Program.count : Program → Nat
  | .option .. => 18
  | .aliases .. => 8
  | .calendar .. => 1
  | .upper .. => 4
  | .empty .. => 4
  | .grid .collation .. => 44
  | .grid .. => 16
  | .alternatives .. => 10

def verify (p : Program) := decide (p.rows.length = p.count) && p.rows.all Row.verify

def Passed (p : Program) := p.rows.length = p.count ∧ Completed p.rows

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,completed ok.2⟩

end JsProof.Test262.IntlKeyword
