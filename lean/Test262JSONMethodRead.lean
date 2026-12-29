import Test262JSONStringMethodsRun

/-! Read fresh box factories, ignored arguments, strict-equality
replacement, explicit Test262Error throws and method literals. Local
factories install both named methods and return the same fresh box. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONStringMethods
open BoundInvocation (Input Reader)
open GeneratorMeta (ascii)
open PrototypeGuards (consume)
open JSONMethodBody (Exit Basic Code CallableExpr)
open JSONStringify (term scalar)
open JsProof.Test262.Runtime (Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | _+1,_,'?'::'?'::_ => none
  | fuel+1,line,'?'::cs => do return ⟨.word "#question",line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonMethods" "unsupported JSON conversion token"

def thrown (ts : Input) : Option Input := do
  let ts ← consume [.word "throw",.word "new",.word "Test262Error",.lp] ts
  match ts with
  | .str _ :: .rp :: .semi :: rest | .rp :: .semi :: rest => some rest
  | _ => none

def simple (owner name : String) (ts : Input) : Option (Basic × Input) := do
  let ts ← consume [.word owner,.dot,.word name,.eq,.word "function",.lp,.rp,.lc] ts
  if let .word "return" :: rest := ts then
    let (v,.semi :: .rc :: .semi :: tail) ← scalar rest | none
    return (.give v,tail)
  let .rc :: .semi :: tail ← thrown ts | none
  return (.raises,tail)

def literalReturn (ts : Input) : Option (Exit × Input) := do
  let (expr,tail) ← term 64 ts
  guard (JSONMethodBody.safe 64 expr && JSONMethodCall.closed 64 expr)
  return (.value expr,tail)

def exitBody (params : List String) : Reader Exit
  | .word "var" :: .word name :: .eq :: ts => do
    guard (BoundInvocation.distinct (name::params))
    let (.boxed tag lit,.semi :: ts) ← term 64 ts | none
    let (str,ts) ← simple name "toString" ts
    let (num,ts) ← simple name "valueOf" ts
    let ts ← consume [.word "return",.word name,.semi] ts
    return (.fresh ⟨tag,lit,str,num⟩,ts)
  | .word "return" :: ts => do
    let (out,.semi :: tail) ← literalReturn ts | none
    return (out,tail)
  | ts => do return (.fail,← thrown ts)

def replacement (key value : String) : Reader Code
  | .word "return" :: .word name :: .same :: ts => do
    guard (name = value)
    let (lit,.word "#question" :: ts) ← scalar ts | none
    let (out,ts) ← literalReturn ts
    let ts ← consume [.colon,.word value,.semi,.rc] ts
    return (.whenValue lit out,ts)
  | .word "if" :: .lp :: .word name :: .same :: ts => do
    guard (name = value)
    let (lit,.rp :: .lc :: ts) ← scalar ts | none
    let (out,ts) ← exitBody [key,value] ts
    let ts ← consume [.rc,.word "return",.word value,.semi,.rc] ts
    return (.whenValue lit out,ts)
  | .word "if" :: .lp :: .word "typeof" :: .word name :: .same :: .str tag ::
      .rp :: .word "return" :: ts => do
    guard (name = value && tag = ascii "bigint")
    let (out,ts) ← literalReturn ts
    let ts ← consume [.semi,.word "else",.word "return",.word value,.semi,.rc] ts
    return (.whenBigInt out,ts)
  | _ => none

def parameters : Reader Code
  | .lp :: .rp :: .lc :: .rc :: ts => some (.always (.value JSONStringValue.undef),ts)
  | .lp :: .rp :: .lc :: ts => do
    let (result,.rc :: tail) ← exitBody [] ts | none
    return (.always result,tail)
  | .lp :: .word key :: .comma :: .word value :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [key,value])
    replacement key value ts
  | _ => none

def function : Reader Code
  | .word "function" :: ts => parameters ts
  | _ => none

def expression : Nat → Reader CallableExpr
  | 0,_ => none
  | n+1,ts => do
    if let some (x,tail) := term 64 ts then return (.term x,tail)
    if let some (fn,tail) := function ts then return (.fn fn,tail)
    let .lc :: ts := ts | none
    let (node,tail) ← match ts with
      | .word "get" :: .word "toJSON" :: .lp :: .rp :: .lc :: more => do
        let .rc :: rest ← thrown more | none
        pure (CallableExpr.getter Objects.JSONWrite.field,rest)
      | .word "toJSON" :: .lp :: more => do
        let (fn,rest) ← parameters (.lp::more)
        pure (CallableExpr.object Objects.JSONWrite.field (.fn fn),rest)
      | _ => do
        let (k,.colon :: more) ← JSONStringify.label ts | none
        guard (k != ascii "__proto__")
        let (expr,rest) ← expression n more
        pure (CallableExpr.object k expr,rest)
    match tail with
    | .rc :: rest | .comma :: .rc :: rest => return (node,rest)
    | _ => none

end JsProof.Test262.JSONStringMethods
