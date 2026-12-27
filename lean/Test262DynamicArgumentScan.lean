import Test262DynamicArgumentSyntax

/-!
Extend Script scanning without changing existing token assignments. Marker strings cannot originate in an IdentifierName. A template component is admitted only for an ASCII path without escapes, line continuations or substitutions. Keep line boundaries around async, return, and the arrow token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgument.Scan
open JsProof.Test262.Runtime

def template : Input → Option (Input × Input)
  | [] => none
  | '`' :: rest => some ([],rest)
  | c :: cs => do
    guard ((idPart c && c != '$') || c == '.' || c == '/' || c == '-')
    let (body,rest) ← template cs
    return (c :: body,rest)

def part (line : Bool) (c : Char) (cs : Input) : Option (Lex.Part × Input) :=
  match c,cs with
  | '|','|' :: '=' :: _ => none
  | '|','|' :: rest => some (.symbol (.word "||"),rest)
  | '?','?' :: _ | '?','.' :: _ => none
  | '?',rest => some (.symbol (.word "?"),rest)
  | '~',rest => some (.symbol (.word "~"),rest)
  | '`',rest => do
    let (body,tail) ← template rest
    return (.symbol (.word (String.ofList ('`' :: body))),tail)
  | _,_ => Lex.read true line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,more) ← part line c cs
    let ts ← scan n p.after more
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Lex.Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scan_sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      rw [scan] at h
      obtain ⟨⟨p,more⟩,step,h⟩ := Objects.Assign.bind_some_iff.mp h
      obtain ⟨rest,tail,h⟩ := Objects.Assign.bind_some_iff.mp h
      cases h
      exact .next step (ih tail)

theorem Scanned.unique {line cs ts us} (a : Scanned line cs ts) (b : Scanned line cs us) :
    ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' later =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans step'))
      rw [ih later]

def tokenize (strict : Bool) (source : String) : Option Tokens := do
  let raw ← Runtime.input strict source
  scan (raw.length+1) true raw

theorem tokenized {strict source ts} (h : tokenize strict source = some ts) :
    Scanned true (bytes source) ts := by
  unfold tokenize at h
  rw [Runtime.input_eq] at h
  exact scan_sound (fuel := (bytes source).length+1) h

theorem same_tokens (strict : Bool) (source : String) :
    tokenize strict source = tokenize false source := by
  unfold tokenize
  rw [Runtime.input_eq,Runtime.input_eq]

end JsProof.Test262.DynamicArgument.Scan
