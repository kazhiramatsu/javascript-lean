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

def opening (f : Form) :=
  let head := if f.fields then "\n\nclass _ {\n" else "\n\n"
  if f.part then head ++ (if f.fields then "  #_" else "var _") else head

def closing (f : Form) :=
  (if f.part then ";\n" else "") ++ (if f.fields then "};\n" else "")

def middle (f : Form) (ns : List Nat) := String.ofList (declarations f ns [])

def render (f : Form) (ns : List Nat) : String :=
  opening f ++ (middle f ns ++ closing f)

/-- The spelling of one declaration only prepends characters. The continuation
    may itself be a further sequence of declarations or the closing delimiter. -/
private theorem next_tail (f : Form) (n : Nat) (a b : List Char) :
    (if f.part then spell f.escapes n (a ++ b)
     else lead f.fields (spell f.escapes n (';' :: '\n' :: (a ++ b)))) =
    (if f.part then spell f.escapes n a
     else lead f.fields (spell f.escapes n (';' :: '\n' :: a))) ++ b := by
  obtain ⟨fields,part,escapes⟩ := f
  cases fields <;> cases part <;> cases escapes <;>
    simp only [spell, hex4, lead, Bool.false_eq_true, ite_false, ite_true] <;>
    repeat' first | rfl | split

private theorem chain (f : Form) (ns ms : List Nat) :
    declarations f (ns ++ ms) [] = declarations f ns [] ++ declarations f ms [] := by
  induction ns with
  | nil => rfl
  | cons n tail ih =>
    simp only [List.cons_append, declarations, ih]
    exact next_tail ..

private theorem consecutive_append (a len : Nat) (tail rest : List Nat) :
    consecutive a len (tail ++ rest) = consecutive a len tail ++ rest := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih => rw [consecutive, consecutive, ih, List.cons_append]

private theorem expand_append (left right : Runs) :
    expand (left ++ right) = expand left ++ expand right := by
  induction left with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨a,d⟩ := pair
    simp only [List.cons_append, expand, ih, consecutive_append]

/-- A certificate over slices retains the single, unsplit grammar. Only the
    individual slice proofs expand runs to literal characters in the kernel. -/
theorem join {f : Form} {a b : String} {left right : Runs}
    (first : a = middle f (expand left)) (last : b = middle f (expand right)) :
    a ++ b = middle f (expand (left ++ right)) := by
  rw [first,last,expand_append]
  unfold middle
  rw [chain,String.ofList_append]

theorem frame {f : Form} {head body tail : String} {runs : Runs}
    (a : head = opening f) (b : body = middle f (expand runs)) (c : tail = closing f) :
    head ++ (body ++ tail) = render f (expand runs) := by
  rw [a,b,c]
  rfl

structure Proposal where
  form : Form
  runs : Runs
  deriving Lean.ToExpr

def Proposal.ok (p : Proposal) : Bool :=
  !p.runs.isEmpty && checkRuns (table p.form.part) 128 p.runs

def Proposal.text (p : Proposal) := render p.form (expand p.runs)

end JsProof.Test262.Unicode
