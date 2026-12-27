import Test262ProtoRealmTerms

/-!
All reachable eval input must be ASCII and must parse as a parenthesized
empty generator expression with the harmless comma prefix. No eval
binding or source text is trusted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read

def generatorExpr (t : Tokens) : Option Tokens :=
  take [.word "function",.star,.lp,.rp,.lc,.rc] t

def indirect (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128))
  let ts ← Runtime.Lex.scan false (s.length + 1) false (s.map Char.ofNat)
  let ts ← generatorExpr (← take [.lp,.number 0,.comma] ts)
  take [.rp] ts

def generator (ts : Tokens) : Option (Source × Tokens) := do
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts
  if let some tail := generatorExpr t then
    return (.current,← take [.rp,.dot,.word "constructor",.semi] tail)
  let (x,t) ← name t
  let ⟨.str s,_⟩::rest ← take [.dot,.word "eval",.lp] t | none
  let [] ← indirect s | none
  return (.globalOf x,← take [.rp,.rp,.dot,.word "constructor",.semi] rest)

def initializer (lexical : Bool) (x : String) (ts : Tokens) : Option (Command × Tokens) := do
  if let some tail := take [.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,
      .word "global",.semi] ts then
    return (.realm x lexical,tail)
  if let some t := take [.word "new"] ts then
    if let some tail := take [.word "Proxy",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,
        .lc,.rc,.rp,.semi] t then
      return (.aux x lexical .proxy,tail)
    if let some tail := take [.word "Function",.lp,.rp,.semi] t then
      return (.actor x lexical .current,tail)
    if let some tail := take [.word "ArrayBuffer",.lp,.number 0,.rp,.semi] t then
      return (.aux x lexical (.buffer false),tail)
    if let some tail := take [.word "SharedArrayBuffer",.lp,.number 0,.rp,.semi] t then
      return (.aux x lexical (.buffer true),tail)
    let (a,t) ← name t
    return (.actor x lexical (.globalOf a),← take [.dot,.word "Function",.lp,.rp,.semi] t)
  if let some (source,t) := generator ts then
    return (.aux x lexical (.generator source),t)
  if let some t := take [.word "function",.lp,.rp,.lc,.rc,.dot,
      .word "bind",.lp,.rp,.semi] ts then
    return (.aux x lexical .bound,t)
  comparison (.create lexical) x ts

def statement (ts : Tokens) : Option (Command × Tokens) := do
  if let some (lexical,t) := declaration ts then
    let (x,t) ← name t
    if let some rest := take [.semi] t then return (.aux x lexical .reserve,rest)
    return ← initializer lexical x (← take [.eq] t)
  if let some t := take [.word "function"] ts then
    let (x,t) ← name t
    return (.aux x false .cleanup,← take [.lp,.rp,.lc,.rc] t)
  let (x,t) ← name ts
  if let some rest := take [.dot,.word "prototype",.eq] t then
    let (v,tail) ← supplied rest
    return (.assign x v,← take [.semi] tail)
  comparison .overwrite x (← take [.eq] t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,rest) ← statement ts
    return c :: (← commands n rest)

end Read

def parse (ts : Tokens) : Option Program := do return ⟨← Read.commands 64 ts⟩
end JsProof.Test262.ProtoRealm
