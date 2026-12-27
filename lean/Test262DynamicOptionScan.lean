import Test262DynamicOptionSyntax

/-!
Extend the existing Script scanner only for || and decimal BigInt tokens. Each BigInt marker starts with a digit, which a normal word cannot do. Keep the exact raw input bytes and line boundaries for restricted productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Scan
open JsProof.Test262.Runtime

def numeral : Input → Option (Input × Input)
  | [] => none
  | 'n' :: rest => do
    guard (!rest.head?.any idPart)
    return (['n'],rest)
  | c :: cs => do
    guard (digit c)
    let (digits,rest) ← numeral cs
    return (c :: digits,rest)

def big (c : Char) (cs : Input) : Option (Lex.Part × Input) := do
  guard (digit c)
  let (digits,rest) ← numeral cs
  guard (decimalBigInt (c :: digits)).isSome
  return (.symbol (.word (String.ofList (c :: digits))),rest)

def part (line : Bool) (c : Char) (cs : Input) : Option (Lex.Part × Input) :=
  match c,cs with
  | '|','|' :: '=' :: _ => none
  | '|','|' :: rest => some (.symbol (.word "||"),rest)
  | _,_ => big c cs <|> Lex.read true line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← part line c cs
    let rest ← scan n p.after tail
    return p.emit line rest

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | step {p : Lex.Part} : part line c cs = some (p,tail) →
      Scanned p.after tail ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {n line cs ts} (h : scan n line cs = some ts) :
    Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,tail⟩,head,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨rest,more,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .step head (ih more)

def tokenize (strict : Bool) (source : String) : Option Tokens := do
  let cs ← Runtime.input strict source
  scan (cs.length+1) true cs

theorem scanned {strict source ts} (ok : tokenize strict source = some ts) :
    Scanned true (bytes source) ts := by
  unfold tokenize at ok
  rw [Runtime.input_eq] at ok
  exact scan_sound (n := (bytes source).length+1) ok

theorem same (strict : Bool) (source : String) :
    tokenize strict source = tokenize false source := by
  unfold tokenize
  rw [Runtime.input_eq,Runtime.input_eq]

end JsProof.Test262.DynamicOption.Scan
