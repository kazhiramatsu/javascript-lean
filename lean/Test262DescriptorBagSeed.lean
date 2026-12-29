import Test262DescriptorBagRun
import Test262FunctionGateRead

/-! Receiver expressions are closed. Their primitive construction
arguments are side-effect-free and unobserved. The only string wrapper
admitted has no indexed own properties. All property keys are checked
against the fresh realm and the selected namespace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.DescriptorBag
open BoundInvocation (Input Reader)

def lexAll := FunctionGate.lexAll

def family : String → Option Family
  | "Object" => some .plain
  | "Boolean" => some .boolean
  | "Number" => some .number
  | "String" => some .string
  | "Function" => some .function
  | "Date" => some .date
  | "RegExp" => some .regexp
  | "Array" => some .array
  | _ => none

def space : String → Option Global
  | "Math" => some .math
  | "JSON" => some .json
  | _ => none

def fresh : Reader Family
  | .lc :: .rc :: .semi :: ts => some (.plain,ts)
  | .lb :: .rb :: .semi :: ts => some (.array,ts)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi :: ts => some (.function,ts)
  | .word "new" :: .word "String" :: .lp :: .rp :: .semi :: ts => some (.string,ts)
  | .word "new" :: .word "RegExp" :: .lp :: .rp :: .semi :: ts => some (.regexp,ts)
  | .word "new" :: .word "Date" :: .lp :: .number _ :: .rp :: .semi :: ts => some (.date,ts)
  | .word "new" :: .word "Number" :: .lp :: .number _ :: .rp :: .semi :: ts
  | .word "new" :: .word "Number" :: .lp :: .minus :: .number _ :: .rp :: .semi :: ts =>
    some (.number,ts)
  | .word "new" :: .word "Boolean" :: .lp :: .word "true" :: .rp :: .semi :: ts
  | .word "new" :: .word "Boolean" :: .lp :: .word "false" :: .rp :: .semi :: ts =>
    some (.boolean,ts)
  | _ => none

structure Context where
  destination : String
  bag : String
  origin : Origin
  flag : Option String

def Context.bindings (ctx : Context) : List String :=
  let localBag := match ctx.origin with | .fresh _ => [ctx.bag] | .builtin _ => []
  ctx.destination :: (localBag ++ ctx.flag.toList)

def flag : Input → Option String × Input
  | .word "var" :: .word x :: .eq :: .word "false" :: .semi :: ts => (some x,ts)
  | ts => (none,ts)

def firstReceiver : Input → Option String
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: _
  | .word x :: .dot :: _ => some x
  | _ => none

def source (dest : String) (ts : Input) : Option (Context × Input) := do
  if let .word "var" :: .word x :: .eq :: more := ts then
    if let some (f,rest) := fresh more then
      let (observed,tail) := flag rest
      return (⟨dest,x,.fresh f,observed⟩,tail)
  let (observed,tail) := flag ts
  let x ← firstReceiver tail
  let ns ← space x
  return (⟨dest,x,.builtin ns,observed⟩,tail)

def start : Reader Context
  | .word "var" :: .word name :: .eq :: .lc :: .rc :: .semi :: ts => do
    let (ctx,rest) ← source name ts
    guard (BoundInvocation.distinct ctx.bindings)
    return (ctx,rest)
  | _ => none

def product : Reader Product
  | .lc :: .rc :: rest => some (.empty,rest)
  | .lc :: .word "value" :: .colon :: ts => do
    let (d,.rc :: rest) ← BoundInvocation.scalar ts | none
    return (.value d,rest)
  | .lc :: .word "set" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .rc :: .rc :: ts => some (.setter,ts)
  | ts => do
    let (d,rest) ← BoundInvocation.scalar ts
    return (.invalid d,rest)

def test : Reader Observe
  | .word "this" :: .word "instanceof" :: .word name :: .semi :: ts => do
    return (.instanceOf (← family name),ts)
  | .lp :: .word "this" :: .same :: .word name :: .rp :: .semi :: ts => do
    return (.equal (← space name),ts)
  | _ => none

def getter (result : Option String) : Reader Getter
  | .word "return" :: ts => do
    let (p,.semi :: rest) ← product ts | none
    return (⟨none,p⟩,rest)
  | .word x :: .eq :: ts => do
    guard (decide (result = some x))
    let (o,.word "return" :: more) ← test ts | none
    let (p,.semi :: rest) ← product more | none
    return (⟨some o,p⟩,rest)
  | _ => none

end JsProof.Test262.DescriptorBag
