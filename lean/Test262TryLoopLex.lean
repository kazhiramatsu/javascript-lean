import Test262TryLoopCheck
import Test262ClassicForUpdateRead

/-!
Global variable slots, dedicated catch parameters and guaranteed unresolvable names are disjoint. The only admitted loose inequality compares strings. A reference in a conditional error message is resolved only when the throw is reached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take tight finish textToken)
open ForOf (smallNumber)
open ForInGuard (ne)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '!','='::'='::cs => some (.symbol ne,cs)
  | '!','='::cs => some (.symbol (.word "!="),cs)
  | '-','='::cs => some (.symbol (.word "-="),cs)
  | c,cs => ClassicForUpdate.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,tail) ← piece line c cs
    pure (p.emit line (← scan n p.after tail))

def lex (src : String) : JsProof.Result Tokens :=
  let cs := bytes src
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "tryLoop" "unsupported transfer token"

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def name : Reader String
  | ⟨.word x,_⟩::ts => some (x,ts)
  | _ => none

def variableName : String → Option Slot
  | "i" => some .i
  | "c" => some (.c 0)
  | "c1" => some (.c 1)
  | "c2" => some (.c 2)
  | "c3" => some (.c 3)
  | "c4" => some (.c 4)
  | "c5" => some (.c 5)
  | "c6" => some (.c 6)
  | "c7" => some (.c 7)
  | "fin" => some (.fin 0)
  | "fin2" => some (.fin 2)
  | "fin3" => some (.fin 3)
  | "fin4" => some (.fin 4)
  | "fin5" => some (.fin 5)
  | "fin6" => some (.fin 6)
  | "fin7" => some (.fin 7)
  | "x" => some (.x 0)
  | "x1" => some (.x 1)
  | "x2" => some (.x 2)
  | "x3" => some (.x 3)
  | _ => none

def localParameter : String → Option Parameter
  | "err" => some .err
  | "e" => some .e
  | "er1" => some .er1
  | "er2" => some .er2
  | "ex1" => some .ex1
  | _ => none

def slot (ts : Tokens) : Option (Slot × Tokens) := do
  let (x,tail) ← name ts
  pure (← variableName x,tail)

def reference (ts : Tokens) : Option (Ref × Tokens) := do
  let (x,tail) ← name ts
  if let some k := variableName x then pure (.global k,tail)
  else pure (.localName (← localParameter x),tail)

def integer (ts : Tokens) : Option (Int × Tokens) := do
  if let some tail := take [.minus] ts then
    let (n,tail) ← smallNumber tail
    guard (n ≠ 0)
    pure (-Int.ofNat n,tail)
  else
    let (n,tail) ← smallNumber ts
    pure (Int.ofNat n,tail)

def literal (ts : Tokens) : Option (Value × Tokens) := do
  if let some (s,tail) := textToken ts then pure (.text s,tail)
  else
    let (n,tail) ← integer ts
    pure (.integer n,tail)

def unbound : Tokens → Option Tokens
  | ⟨.word "someValue",_⟩::ts | ⟨.word "y",_⟩::ts | ⟨.word "z",_⟩::ts => some ts
  | _ => none

def failure (ts : Tokens) : Option (Simple × Tokens) := do
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  if let some tail := take [.plus] ts then
    let (r,tail) ← reference tail
    pure (.message r,← take [.rp] tail)
  else pure (.fail,← take [.rp] ts)

def operand (ts : Tokens) : Option (Simple × Tokens) := do
  if let some (x,tail) := literal ts then pure (.raise (.literal x),tail)
  else
    let (r,tail) ← reference ts
    pure (.raise (.read r),tail)

def throwing (ts : Tokens) : Option (Stmt × Tokens) := do
  let ts ← tight (← take [.word "throw"] ts)
  let (x,ts) ← failure ts <|> operand ts
  pure (.simple x,← finish ts)

def relation : Reader Comparison
  | ⟨.same,_⟩::ts => some (.strictEqual,ts)
  | ⟨.word "!==",_⟩::ts => some (.strictUnequal,ts)
  | ⟨.word "!=",_⟩::ts => some (.textUnequal,ts)
  | _ => none

end JsProof.Test262.TryLoop
