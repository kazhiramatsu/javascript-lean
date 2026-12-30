import Test262IntlSignSyntax

/-!
The source parser checks all array literals, trailing commas, option
bindings, destructuring references and complete assertion sequences.
Exactly the same parser can carry the two part-object fields per entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


open Intl.Sign
open PromiseMethod (take Reader)
namespace Read

variable {α : Type}

def tableRows (one : Reader α) : List Display → Reader (List (List α))
  | [],ts => some ([],ts)
  | m::ms,ts => do
    let head ← take [.lb,literal m.key,.comma] ts
    let (row,t) ← IntlNumeral.Read.rows one 10 head
    let (rest,tail) ← tableRows one ms (← take [.comma] t)
    return (row::rest,tail)

def readCalls (parts : Bool) (f : Form) (one : Reader α) : Nat → List Operand → Reader (List α)
  | _,[],ts => some ([],ts)
  | i,a::args,ts => do
    let head ← take (call parts f a) ts
    let (v,t) ← one head
    let u ← take (endCall parts f i a) t
    let (vs,tail) ← readCalls parts f one (i+1) args u
    return (v::vs,tail)

def boundCalls (parts : Bool) (f : Form) : Nat → List Operand → Tokens → Option Tokens
  | _,[],ts => some ts
  | i,a::args,ts => do
    let rest ← take (call parts f a ++ binding f i ++ endCall parts f i a) ts
    boundCalls parts f (i+1) args rest

def table (parts : Bool) (one : Reader α) (ts : Tokens) : Option (Commands α) := do
  let t ← take [.word "const",.word "tests",.eq,.lb] ts
  let (rows,u) ← tableRows one Form.decimal.modes t
  let f := if (rows.head?.map List.length) = some 6 then Form.currency else Form.decimal
  let head ← take ([.rb,.semi] ++ loop f) u
  let (loc,rest) ← create f head
  let last ← boundCalls parts f 0 f.arguments rest
  let [] ← take [.rc] last | none
  return ⟨loc,f,rows⟩

def direct (parts : Bool) (one : Reader α) (f : Form) (ts : Tokens) : Option (Commands α) := do
  guard (!f.table ∧ (parts = false ∨ f ≠ .rounding))
  let head ← if parts && f = .negative then
    take [.word "const",.word "signDisplay",.eq,literal "negative",.semi] ts else some ts
  let (loc,rest) ← create f head
  let (row,[]) ← readCalls parts f one 0 f.arguments rest | none
  return ⟨loc,f,[row]⟩

def program (parts : Bool) (one : Reader α) (ts : Tokens) : Option (Commands α) :=
  match ts with
  | ⟨.word "const",_⟩::⟨.word "tests",_⟩::_ => table parts one ts
  | _ => direct parts one .rounding ts <|> direct parts one .accounting ts <|>
      direct parts one .negative ts
end Read

def parse (ts : Tokens) : Option Program := Read.program false Read.text ts
end JsProof.Test262.IntlSign
