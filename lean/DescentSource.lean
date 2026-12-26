import Descent
import Syntax

/-!
A strict module containing a single unary declaration, private or exported.
Every word is consumed as a whole. The only accepted literals are unsigned
decimal BigInts. There are no comments, aliases, rebinding or other
top-level statements. This is a source subset, not a general JS frontend.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 6000

namespace JsProof.Descent.Source

structure Declaration where
  exported : Bool
  name : String
  parameter : String
  scheme : Scheme
  deriving Repr

private inductive Token where
  | word (name : String) (lineBefore : Bool)
  | literal (value : Int)
  | lp | rp | lc | rc | question | colon | semi | equal
  | arithmetic (op : Op)

private def wordEnd (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: cs =>
    if idPart c then wordEnd (c :: acc) cs else (acc.reverse, c :: cs)

private def scan (c : Char) (cs : List Char) (line : Bool) :
    Option (Token × List Char) := do
  if idPart c then
    let (run, tail) := wordEnd [c] cs
    if digit c then
      let value ← decimalBigInt run
      return (.literal value, tail)
    return (.word (String.ofList run) line, tail)
  match c, cs with
  | '=', '=' :: '=' :: tail => return (.equal, tail)
  | '(', _ => return (.lp, cs)
  | ')', _ => return (.rp, cs)
  | '{', _ => return (.lc, cs)
  | '}', _ => return (.rc, cs)
  | '?', _ => return (.question, cs)
  | ':', _ => return (.colon, cs)
  | ';', _ => return (.semi, cs)
  | '+', _ => return (.arithmetic .add, cs)
  | '-', _ => return (.arithmetic .sub, cs)
  | '*', _ => return (.arithmetic .mul, cs)
  | _, _ => none

private def tokenize (rev : List Token) (line : Bool) :
    Nat → List Char → Option (List Token)
  | _, [] => some rev.reverse
  | 0, _ => none
  | fuel+1, c :: cs => do
    if whitespace c then
      tokenize rev (line || c == '\n' || c == '\r') fuel cs
    else
      let (token, rest) ← scan c cs line
      tokenize (token :: rev) false fuel rest

private def declaration (exported : Bool) (ts : List Token) : Option Declaration := do
  let .word kw _ :: .word name _ :: .lp :: .word param _ :: .rp :: .lc ::
      .word ret _ :: .word tested false :: .equal :: .literal base :: .question ::
      .literal seed :: .colon :: .word left _ :: .arithmetic op :: .word fn _ ::
      .lp :: .word arg _ :: .arithmetic .sub :: .literal step :: .rp :: .semi :: .rc :: [] := ts
    | none
  if kw ≠ "function" ∨ ret ≠ "return" then none else
  if !identifier name || !identifier param then none else
  if name = param ∨ name ≠ fn ∨ tested ≠ param ∨ left ≠ param ∨ arg ≠ param then none else
  if h : 0 < step.toNat then
    some ⟨exported, name, param, ⟨base, seed, op, step.toNat, h⟩⟩
  else none

private def read (text : String) : Option Declaration := do
  let ts ← tokenize [] false text.utf8ByteSize (bytes text)
  match ts with
  | .word head _ :: rest =>
    if head = "export" then declaration true rest else declaration false ts
  | _ => none

def parseOne (text : String) : JsProof.Result Declaration :=
  match read text with
  | some d => .ok d
  | none => reject "unsupported-descent" "expected a single descending BigInt function"

def Corresponds (text : String) (d : Declaration) : Prop := parseOne text = .ok d

def Executes (text : String) (x value : Int) (steps : Nat) : Prop :=
  ∃ d, Corresponds text d ∧ Exec d.scheme.body x value steps

def Satisfies (text : String) (pre : Int → Prop) (post : Int → Int → Prop) : Prop :=
  ∃ d, Corresponds text d ∧ Total d.scheme.body pre post

def Divergent (text : String) (x : Int) : Prop :=
  ∃ d, Corresponds text d ∧ Diverges d.scheme.body (start d.scheme.body x)

namespace Corresponds

variable {text : String} {d d' : Declaration}

theorem unique (parsed : Corresponds text d) (other : Corresponds text d') : d = d' :=
  Except.ok.inj (Eq.trans (Eq.symm parsed) other)

theorem executes_iff (parsed : Corresponds text d) (x value : Int) (steps : Nat) :
    Executes text x value steps ↔
      x = d.scheme.input (d.scheme.depth x) ∧
      value = d.scheme.fold (d.scheme.depth x) ∧ steps = cost (d.scheme.depth x) := by
  rw [← d.scheme.exec_iff]
  constructor
  · rintro ⟨other, h, path⟩
    cases parsed.unique h
    exact path
  · exact fun path => ⟨d, parsed, path⟩

theorem divergent_iff (parsed : Corresponds text d) (x : Int) :
    Divergent text x ↔ ¬ d.scheme.Reaches x := by
  rw [← d.scheme.diverges_iff]
  constructor
  · rintro ⟨_, h, path⟩
    cases parsed.unique h
    exact path
  · exact fun path => ⟨d, parsed, path⟩

theorem satisfies_iff (parsed : Corresponds text d) (pre : Int → Prop)
    (post : Int → Int → Prop) :
    Satisfies text pre post ↔ Total d.scheme.body pre post := by
  constructor
  · rintro ⟨_, h, valid⟩
    cases parsed.unique h
    exact valid
  · exact fun valid => ⟨d, parsed, valid⟩

theorem refuted {pre post x actual n} (parsed : Corresponds text d)
    (bad : Counterexample d.scheme.body pre post x actual n) :
    Executes text x actual n ∧ ¬ Satisfies text pre post :=
  ⟨⟨d, parsed, bad.observed⟩, fun h => bad.refutes ((parsed.satisfies_iff pre post).mp h)⟩

end Corresponds

end JsProof.Descent.Source
