import Test262FunctionGateTerms

/-! A constructor probe is evaluated inside its try statement.
The function produced by Function(...) is used only to retrieve a
method. The parser validates its complete body before admitting it.
A failing guard has to reach the actual TypeError catch assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.FunctionGate
open Objects.FunctionGate (Method)
open BoundInvocation (Input Reader distinct safeReturn)
open JsProof.Test262.Runtime (Tokens)

def safeThrow : Tokens → Bool
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => safeThrow rest
  | _ => true

def caught : Input → Option Input
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .str _ :: .rp :: .semi ::
    .rc :: .word "catch" :: .lp :: .word name :: .rp :: .lc ::
    .word "assert" :: .lp :: .word x :: .word "instanceof" :: .word "TypeError" :: ts => do
    guard (BoundInvocation.identifier name && name == x)
    let .rc :: tail ← finalCall ts | none
    return tail
  | _ => none

def getMethod : Reader (Bool × Method)
  | .word "Function" :: .dot :: .word m :: rest => do return ((false,← method m),rest)
  | ts => do
    let (_,.dot :: .word m :: after) ← ForwardReceiver.compiled ts | none
    return ((true,← method m),after)

def construct : Reader (Bool × Method)
  | .word "new" :: .lp :: ts => do
    let (pair,.rp :: .semi :: rest) ← getMethod ts | none
    return (pair,rest)
  | .word "new" :: .word "Function" :: .dot :: .word m :: .semi :: rest => do
    return ((false,← method m),rest)
  | _ => none

def newProbe : Reader Site
  | .word "var" :: .word x :: .eq :: ts => do
    if let some ((dynamic,m),rest) := construct ts then
      guard (BoundInvocation.identifier x)
      return (.construct dynamic m,rest)
    let ((dynamic,m),.semi :: after) ← getMethod ts | none
    let (y,more) ← allocate x after
    guard (distinct [x,y])
    return (.construct dynamic m,more)
  | _ => none

def beforeCatch (env : Bindings) : Reader Site
  | .word "try" :: .lc :: ts => do
    let (op,rest) ← operation env ts
    return (op,← caught rest)
  | ts => assertion env ts

def list (env : Bindings) : Nat → Input → Option (List Site)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (op,rest) ← beforeCatch env xs
    return op :: (← list env n rest)

def parseInput : Input → Option Program
  | .word "try" :: .lc :: .word "var" :: ts => do
    let (op,rest) ← newProbe (.word "var" :: ts)
    let [] ← caught rest | none
    return ⟨.base,[op]⟩
  | ts => do
    let ((init,env),rest) ← prepare ts
    guard env.valid
    return ⟨init,← list env 32 rest⟩

def parse (ts : Tokens) : Option Program := do
  guard (safeReturn ts && safeThrow ts)
  parseInput (ts.map Runtime.Token.lexeme)

theorem gap_excluded (line : Bool) (next : Runtime.Lexeme) (rest : Tokens) :
    parse (⟨.word "throw",line⟩ :: ⟨next,true⟩ :: rest) = none := by
  rw [parse,safeThrow,Bool.and_false]
  rfl

end JsProof.Test262.FunctionGate
