import Test262RegexpFlagsLiteral

/-! Parse each complete assertion, including the last effect assertion
after a borrowed call. No unknown declaration or assignment is skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13500

namespace JsProof.Test262.RegexpFlags
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def error : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def command (env : Env) : Reader Command
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (arg,.comma :: .text expected :: tail) ← input env xs | none
    return (.check arg (.returned expected),← close none tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma :: xs => do
    let (arg,tail) ← input env (← BoxedMethod.Parser.callback xs)
    return (.check arg (← error kind),← close none (← blockEnd tail))
  | .word obj :: .dot :: .word prop :: .gt :: xs => do
    guard (env.object = some obj)
    let (v,.semi :: tail) ← value env xs | none
    return (.assign (← flag prop) v,tail)
  | ts => do
    let (arg,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word name :: .comma :: .text log :: tail) ← borrowed env ts | none
    guard (env.log = some name)
    return (.check arg (.log log),← close none tail)

def read : Nat → Env → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.word "var" :: .word name :: .gt :: xs => do
    guard (env.safe name)
    if let .text [] :: .semi :: tail := xs then
      guard env.log.isNone
      return ← read n {env with log := some name} tail
    if let .lc :: tail := xs then
      guard env.object.isNone
      let (entries,.semi :: rest) ← fields env [] 9 tail | none
      return .bind entries :: (← read n {env with object := some name} rest)
    let .dot :: .word "get" :: .semi :: rest ← snapshot xs | none
    guard env.getter.isNone
    return .capture :: (← read n {env with getter := some name} rest)
  | n+1,env,ts => do
    let (cmd,rest) ← command env ts
    return cmd :: (← read n env rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.read ts.length {} (StringScripts.Parser.kinds false ts)
  guard (p.any tested)
  return p

end JsProof.Test262.RegexpFlags
