import Test262UnicodeNames

/-!
A generative lexical grammar for the two declaration shapes. Literal
characters and escapes produce the very same decoded names. Rendering
includes every delimiter, space and line terminator in the body.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode

structure Form where
  fields : Bool
  part : Bool
  escapes : Bool
  deriving Lean.ToExpr

def digit (v : Nat) := Char.ofNat (if v < 10 then v + 48 else v + 55)

def hex4 (cp : Nat) (tail : List Char) :=
  digit (cp / 4096 % 16) :: digit (cp / 256 % 16) ::
    digit (cp / 16 % 16) :: digit (cp % 16) :: tail

def spell (escapes : Bool) (cp : Nat) (tail : List Char) : List Char :=
  if escapes then
    '\\' :: 'u' ::
      if cp < 0x10000 then hex4 cp tail
      else
        let rest := digit (cp / 0x10000 % 16) :: hex4 cp ('}' :: tail)
        '{' :: (if cp < 0x100000 then rest else digit (cp / 0x100000) :: rest)
  else Char.ofNat cp :: tail

def lead (fields : Bool) (tail : List Char) : List Char :=
  if fields then ' ' :: ' ' :: '#' :: tail else 'v' :: 'a' :: 'r' :: ' ' :: tail

def declarations (form : Form) : List Nat → List Char → List Char
  | [], tail => tail
  | n :: ns, tail =>
    let rest := declarations form ns tail
    if form.part then spell form.escapes n rest
    else lead form.fields (spell form.escapes n (';' :: '\n' :: rest))

def render (f : Form) (ns : List Nat) : String :=
  let close := if f.fields then ['}', ';', '\n'] else []
  let body := if f.part then
      lead f.fields ('_' :: declarations f ns (';' :: '\n' :: close))
    else declarations f ns close
  String.ofList ('\n' :: '\n' ::
    if f.fields then 'c' :: 'l' :: 'a' :: 's' :: 's' :: ' ' :: '_' :: ' ' :: '{' :: '\n' :: body
    else body)

structure Proposal where
  form : Form
  runs : Runs
  deriving Lean.ToExpr

def Proposal.ok (p : Proposal) : Bool :=
  !p.runs.isEmpty && checkRuns (table p.form.part) 128 p.runs

def Proposal.text (p : Proposal) := render p.form (expand p.runs)

end JsProof.Test262.Unicode
