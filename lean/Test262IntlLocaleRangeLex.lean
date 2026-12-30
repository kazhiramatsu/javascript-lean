import ObjectIntlLocaleKind
import Test262IntlRejectSyntax

/-!
Only contiguous decimal BigInt literals acquire the internal marker.
Diagnostic templates are either printable ASCII or a string with one
plain identifier interpolation. Mixed contents, escapes and computed
substitutions cannot bypass the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleRange
open Values Objects


abbrev OptionKind := Intl.LocaleOptions.Kind
abbrev Tokens := Runtime.Tokens

inductive Program where
  | loop (k : OptionKind) (xs : List Objects.Value)
  | overrideTag (plain qualified region : Text)
  deriving Repr, Lean.ToExpr

inductive Profile where
  | ordinary | weekday | variants
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.profile : Program → Profile
  | .loop .weekday _ => .weekday
  | .loop .variants _ => .variants
  | _ => .ordinary

private def bigDigits : Nat → List Char → Option (Nat × List Char)
  | n,'n'::t => if t.head?.any idPart then none else some (n,t)
  | n,d::t => if digit d then bigDigits (10*n + (d.toNat - 48)) t else none
  | _,[] => none

private def big (c : Char) (t : List Char) : Option (Nat × List Char) := do
  guard (digit c && !(c = '0' && t.head?.any digit))
  bigDigits (c.toNat - 48) t

private def literal (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '$' && c != '`'

private def messageEnd : List Char → Option (List Char)
  | [] => none
  | '`'::rest => some rest
  | c::rest => if literal c then messageEnd rest else none

private def message : List Char → Option (String × List Char)
  | [] => none
  | '$'::'{'::c::cs => do
    let (.symbol (.word name),'}'::t) ← Runtime.Lex.read false false c cs | none
    return (name,← messageEnd t)
  | c::cs => if literal c then message cs else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    if let some t := messageEnd cs then
      return ⟨.word "#plain",line⟩::(← scan n false t)
    let (name,t) ← message cs
    return ⟨.word "#substitution",line⟩::⟨.word name,false⟩::(← scan n false t)
  | n+1,line,c::cs => do
    if let some (z,t) := big c cs then
      guard (z ≤ 100000)
      return ⟨.word "#big",line⟩::⟨.number z,false⟩::(← scan n false t)
    let (part,rest) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 32768 then reject "syntax" "large Locale option script"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Locale option token"
  | some ts => .ok ts
end JsProof.Test262.IntlLocaleRange
