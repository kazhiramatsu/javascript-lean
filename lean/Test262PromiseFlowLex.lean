import Test262PromiseFlowSyntax

/-!
Only the single exact 0n literal is added to the shared token grammar. The synthetic word starts with a decimal digit and cannot arise from an identifier. The single admitted occurrence is a non-callable iterator return property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '0','n' :: tail =>
    if tail.head?.any idPart then none else some (.symbol (.word "0n"),tail)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,rest) ← extra line c cs
    let more ← scan n part.after rest
    return part.emit line more

def lexAll (body : String) : Result Tokens :=
  let chars := JsProof.bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => JsProof.reject "syntax" "unsupported combinator token"

inductive Scanned : Bool → List Char → Tokens → Prop where
  | endOf : Scanned line [] []
  | more : extra line c cs = some (p,rest) → Scanned p.after rest tail →
      Scanned line (c :: cs) (p.emit line tail)

theorem scan_sound {n line chars ts} (ok : scan n line chars = some ts) :
    Scanned line chars ts := by
  induction n generalizing line chars ts with
  | zero =>
    cases chars with
    | nil => cases ok; exact .endOf
    | cons => cases ok
  | succ n ih =>
    cases chars with
    | nil => cases ok; exact .endOf
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,rest⟩,step,more⟩ := Async.bind_some ok
      obtain ⟨tail,ran,eq⟩ := Async.bind_some more
      cases eq
      exact .more step (ih ran)

theorem suffix_blocked {c : Char} {tail : List Char} (part : idPart c = true) (line : Bool) :
    extra line '0' ('n' :: c :: tail) = none := by
  change (if idPart c then none else _) = _
  rw [part]
  rfl

end JsProof.Test262.PromiseFlow
