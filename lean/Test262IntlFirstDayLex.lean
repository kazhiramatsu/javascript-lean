import Test262PromiseMethodLex

/-!
Contiguous decimal BigInts and a pair of plain diagnostic
template substitutions. The template variables are retained for
comparison with their respective for-of bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values


abbrev Tokens := Runtime.Tokens

namespace Read
def group : Nat → List Char → Option (Nat × List Char)
  | n,'n'::rest => if rest.head?.any idPart then none else some (n,rest)
  | n,x::tail => if digit x then group (10*n + (x.toNat - 48)) tail else none
  | _,[] => none

def big (c : Char) (t : List Char) : Option (Nat × List Char) := do
  guard (digit c && !(c = '0' && t.head?.any digit))
  group (c.toNat-48) t

def printable (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '$' && c != '`'

def message : List Char → Option (String × List Char)
  | [] => none
  | '$'::'{'::c::cs => do
    let (.symbol (.word name),'}'::t) ← Runtime.Lex.read false false c cs | none
    return (name,t)
  | x::xs => if printable x then message xs else none

def endMsg : List Char → Option (List Char)
  | [] => none
  | '`'::cs => some cs
  | x::xs => if printable x then endMsg xs else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,'`'::cs => do
    let (id,t) ← message cs
    let ("expected",t) ← message t | none
    return ⟨.word "#msg",line⟩::⟨.word id,false⟩::(← scan n false (← endMsg t))
  | n+1,line,c::cs => do
    if let some (z,t) := big c cs then
      guard (z ≤ 1000)
      return ⟨.word "#big",line⟩::⟨.number z,false⟩::(← scan n false t)
    let (part,rest) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after rest)

end Read
def lexAll (s : String) : Result Tokens :=
  match Read.scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported firstDayOfWeek token"
end JsProof.Test262.IntlFirstDay
