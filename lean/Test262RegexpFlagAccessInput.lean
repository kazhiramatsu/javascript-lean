import Test262RegexpFlagAccessRun

/-! Resolve one extracted getter, an optional symbol and each explicit
receiver. The arguments object is local to a normal function callback.
The parser admits no variable bindings from the calling environment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.RegexpFlagAccess.Parser
open Objects
open RegExpFlags (Flag)
open TypedArrayBrands (Tokens Reader)

structure Binding where
  name : String
  f : Flag
  symbol : Option String := none

def header (ts : Tokens) : Option (Option Binding × Tokens) := do
  let .word "var" :: _ := ts | return (none,ts)
  let (b,rest) ← RegexpFlagProperty.Parser.snapshot ts
  guard b.extracted
  let .flag f := b.site | none
  if let .word "var" :: .word sym :: .gt :: .word "Symbol" :: .lp :: .rp :: .semi ::
      tail := rest then
    guard (Realm.scriptIdentifier sym && sym != b.name)
    return (some ⟨b.name,f,some sym⟩,tail)
  return (some ⟨b.name,f,none⟩,rest)

def recv (b : Binding) (localArguments : Bool) : Reader Receiver
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => some (.prototype,xs)
  | .word "Symbol" :: .lp :: .rp :: xs
  | .word "Symbol" :: .lp :: .text _ :: .rp :: xs => some (.symbol,xs)
  | .lc :: .rc :: xs => some (.other .plain,xs)
  | .lb :: .rb :: xs => some (.other .array,xs)
  | .lp :: .rp :: .word "=>" :: .lc :: .rc :: xs => some (.other .closure,xs)
  | .word "arguments" :: xs =>
    if localArguments then some (.other .arguments,xs) else none
  | ts => do
    if let .word name :: xs := ts then
      if b.symbol == some name then return (.symbol,xs)
    let (d,xs) ← BoxedMethod.Parser.literal ts
    return (.primitive d,xs)

def borrowed (b : Binding) (localArguments : Bool) : Reader Receiver
  | .word name :: .dot :: .word "call" :: .lp :: xs => do
    guard (b.name = name)
    let (x,.rp :: tail) ← recv b localArguments xs | none
    return (x,tail)
  | _ => none

def construct : Reader StringFlags.Literal
  | .word "new" :: .word "RegExp" :: .lp :: .text [body] :: .comma :: .text codes ::
      .rp :: xs => do
    guard (StringFlags.permits body)
    return (⟨body,codes⟩,xs)
  | _ => none

def direct (ts : Tokens) : Option ((StringFlags.Literal × Flag) × Tokens) := do
  let (rx,.dot :: .word prop :: tail) ← StringFlags.Parser.token ts <|> construct ts | none
  guard rx.valid
  let f ← RegExpFlags.order.find? (fun f => f.spelling == prop)
  return ((rx,f),tail)

end JsProof.Test262.RegexpFlagAccess.Parser
