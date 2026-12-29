import Test262HTMLDDANullishScan

/-! The helpers are declarations, with no default initializers. Strict
inequality only evaluates the diagnostic template in a failing branch.
The two eval calls are direct calls with the local parameter as input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish
open Objects
open GeneratorMeta (V num flag)
open BoundInvocation (Reader)
open PrototypeGuards (consume)

def helperDeclarations (ts : Input) : Option Program := do
  let t ← consume [.word "function",.word "shouldBe",.lp,.word "actual",.comma,.word "expected",.rp,
    .lc,.word "if",.lp,.word "actual",.word "!==",.word "expected",.rp,
    .word "throw",.word "new",.word "Error",.lp,.word "<diagnostic>",.rp,.semi,.rc] ts
  let direct : Input := [.word "eval",.lp,.word "script",.rp,.semi]
  let t ← consume ([.word "function",.word "shouldNotThrow",.lp,.word "script",.rp,.lc]
    ++ direct ++ [.rc]) t
  let [] ← consume ([.word "function",.word "shouldThrowSyntaxError",.lp,.word "script",.rp,
    .lc,.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc] ++ direct ++ [.rc,.rp,.semi,.rc]) t | none
  return .helpers

def many (reader : Reader α) : Nat → Reader (List α)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (a,t) ← reader ts
    let (more,rest) ← many reader n t
    return (a::more,rest)

def literal : Reader V
  | .number n :: t => some (num n,t)
  | .str s :: t => some (.primitive (.text s),t)
  | .word "true" :: t => some (flag true,t)
  | .word "false" :: t => some (flag false,t)
  | .word "null" :: t => some (.primitive .null,t)
  | .word "undefined" :: t => some (.undef,t)
  | .word "Infinity" :: t => some (.primitive (.number .posInfinity),t)
  | _ => none

def expect (ts : Input) : Option (V × Input) := do
  let .comma :: t := ts | none
  let (v,.rp :: .semi :: rest) ← literal t | none
  return (v,rest)

def rightOperand : Reader V
  | .word "??" :: t => literal t
  | _ => none

def structured : Reader (Basis × Input)
  | .lc :: .rc :: rest => some ((.object,[.word "instanceof",.word "Object"]),rest)
  | .lb :: .rb :: rest => some ((.array,[.word "instanceof",.word "Array"]),rest)
  | .lc :: .word "x" :: .colon :: t => do
    let (v,.rc :: rest) ← literal t | none
    return ((.field v,[.dot,.word "x"]),rest)
  | .lb :: t => do
    let (v,.rb :: rest) ← literal t | none
    return ((.indexed v,[.lb,.number 0,.rb]),rest)
  | _ => none

def basic : Reader Basic
  | .word "shouldBe" :: .lp :: .lp :: t => do
    let ((obj,action),t) ← structured t
    let (rhs,.rp :: rest) ← rightOperand t | none
    let (answer,after) ← expect (← consume action rest)
    return (⟨obj,rhs,answer⟩,after)
  | .word "shouldBe" :: .lp :: t => do
    let (v,t) ← literal t
    let (rhs,t) ← rightOperand t
    let (answer,after) ← expect t
    return (⟨.scalar v,rhs,answer⟩,after)
  | _ => none

def basics (ts : Input) : Option Program := do
  let t ← consume [.word "function",.word "testBasicCases",.lp,.rp,.lc] ts
  let (body,t) ← many basic 12 t
  let t ← consume [.word "shouldBe",.lp,.word "typeof",.lp,.word "$262",.dot,.word "IsHTMLDDA"] t
  let (rhs,.rp :: t) ← rightOperand t | none
  let (answer,t) ← expect t
  let .number n :: t ← consume [.rc,.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<"] t | none
  let [] ← consume [.semi,.word "i",.increment,.rp,.word "testBasicCases",.lp,.rp,.semi] t | none
  return .basics (body ++ [⟨.host,rhs,answer⟩]) n

def probeLine (ts : Input) : Option (Probe × Input) := do
  let .word "shouldBe" :: .lp :: t := ts | none
  let (withNaN,t) := match t with
    | .word "isNaN" :: .lp :: rest => (true,rest)
    | _ => (false,t)
  let .number n :: operator :: .word "null" :: .word "??" :: .number rhs :: t := t | none
  let op ← BinaryScript.Read.binary operator
  match op with
  | .order _ | .equal .. | .numeric _ => pure ()
  | _ => none
  let (v,t) ← expect (← consume (if withNaN then [.rp] else []) t)
  return (⟨n,op,rhs,withNaN,v⟩,t)

def probes (last : Bool) (ts : Input) : Option Program := do
  let (ps,t) ← many probeLine 10 ts
  if !last then
    guard t.isEmpty
    return .probes ps none
  let t ← consume [.word "shouldBe",.lp,.lp,.word "void",.number 0,.rp] t
  let (rhs,t) ← rightOperand t
  let (answer,[]) ← expect t | none
  return .probes ps (some ⟨.scalar .undef,rhs,answer⟩)

end JsProof.Test262.HTMLDDANullish
