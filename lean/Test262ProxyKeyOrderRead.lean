import Test262ProxyKeyOrderTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ProxyKeyOrder
open Objects
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume)

def operation : String → Option Action
  | "freeze" => some (.integrity (.set .frozen))
  | "seal" => some (.integrity (.set .sealed))
  | "isFrozen" => some (.integrity (.check .frozen))
  | "isSealed" => some (.integrity (.check .sealed))
  | "defineProperties" => some (.gather .define)
  | "getOwnPropertyDescriptors" => some (.gather .describe)
  | _ => none

def execute (id : String) : Reader Action
  | .word "Object" :: .dot :: .word name :: .lp :: ts => do
    let op ← operation name
    let rest ← match op with
      | .gather .define => consume [.lc,.rc,.comma] ts
      | _ => some ts
    return (op,← consume [.word id,.rp,.semi] rest)
  | _ => none

def entry (symbol : String) : Reader Key
  | .str name :: rest => some (.string name,rest)
  | .word name :: rest => if name == symbol then some (.symbol 0,rest) else none
  | _ => none

def expected (symbol : String) : Nat → Input → Option (List Key)
  | _, [.rb,.rp,.semi] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (x,rest) ← entry symbol ts
    match rest with
    | .comma :: tail => return x :: (← expected symbol fuel tail)
    | [.rb,.rp,.semi] => return [x]
    | _ => none

def decode : Input → Option Program
  | .word "var" :: .word base :: .eq :: .lc :: .rc :: .semi ::
      .word "var" :: .word symbol :: .eq :: .word "Symbol" :: .lp :: .rp :: .semi :: ts => do
    let (fields,rest) ← entries base symbol ts.length ts
    let (prep,.word "var" :: .word log :: .eq :: .lb :: .rb :: .semi ::
      .word "var" :: .word p :: .eq :: body) ← before base rest | none
    guard (names [base,symbol,log,p])
    let (trap,next) ← create base log body
    let (action,assertion) ← execute p next
    if let .gather _ := action then guard (decide (trap = .hide))
    let tail ← consume [.word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb]
      assertion
    return ⟨⟨fields,prep,trap,action⟩,← expected symbol tail.length tail⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (PrototypeGuards.lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts p} (ok : parse ts = some p) :
    PrototypeGuards.lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ProxyKeyOrder
