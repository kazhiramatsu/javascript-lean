import Test262ModuleGlobalSyntax

/-!
Strict module scanner with a single additional comparison operator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleGlobal
open Values

open JsProof.Test262.Runtime
namespace Scan

-- Reserve the bang tag *only in this scanner* for one contiguous !==.
-- A bare !, !=, ! ==, or ! /* comment */ === cannot acquire this tag.
-- Whitespace, comments and quoted strings remain atomic scanner steps.
def part (line : Bool) (c : Char) (cs : Input) : Option (Lex.Part × Input) :=
  if c == '!' then
    match cs with
    | '=' :: '=' :: rest => some (.symbol .bang,rest)
    | _ => none
  else Lex.read false line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c :: cs => do
    let (p,more) ← part line c cs
    let ts ← scan fuel p.after more
    return p.emit line ts

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Lex.Part} : part line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases head : part line c cs with
      | none => simp [scan,head] at h
      | some pair =>
        obtain ⟨p,more⟩ := pair
        cases tail : scan fuel p.after more with
        | none => simp [scan,head,tail] at h
        | some us =>
          simp [scan,head,tail] at h
          subst ts
          exact .next head (ih tail)

theorem contiguous (line : Bool) (rest : Input) :
    part line '!' ('=' :: '=' :: rest) = some (.symbol .bang,rest) := by rfl

def tokenize (body : String) : Option Tokens :=
  let input := bytes body
  scan (input.length+1) true input

theorem from_text {body ts} (h : tokenize body = some ts) :
    Scanned true (bytes body) ts := sound h

end Scan

end JsProof.Test262.ModuleGlobal
