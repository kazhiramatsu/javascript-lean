import Test262RegExpClosureRows

/-! The callback scope resolves a formal parameter before any captured
binding. Captured names must be valid non-global identifiers, and each
access requires an actual preceding declaration in the evaluator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpClosures.Parser
open Objects (Key)
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)
open RegExpWord.Parser (fresh)
open PrimitiveHome (key)

structure Scope where
  params : List String := []
  receiver : Bool := false

def safe (name : String) := fresh ["arguments","eval"] name

def captured (s : Scope) (name : String) := safe name && !s.params.contains name

def reference (s : Scope) (name : String) : Option Base := do
  if name = "this" then
    guard s.receiver
    return .self
  guard (captured s name)
  return .named name

def parameter (name : String) : List String → Option Nat
  | [] => none
  | x :: xs => if name = x then some 0 else (parameter name xs).map Nat.succ

def property : String → Option Key
  | "lastIndex" => some Objects.RegExpExec.lastKey
  | "lastIndex_" => some (key "lastIndex_")
  | "index" => some Objects.RegExpUnit.indexKey
  | _ => none

def access (s : Scope) : Reader Term
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | .lc :: .rc :: xs => some (.empty,xs)
  | .lc :: .word "index" :: .colon :: xs => do
    let (d,.rc :: tail) ← literal xs | none
    return (.index d,tail)
  | .word name :: .dot :: .word prop :: xs => do
    return (.property (← reference s name) (← property prop),xs)
  | .word "this" :: xs => do guard s.receiver;return (.receiver,xs)
  | .word name :: xs => do
    guard (safe name)
    if let some i := parameter name s.params then return (.argument i,xs)
    return (.variableName name,xs)
  | _ => none

def value (s : Scope) (xs : Tokens) : Option (Term × Tokens) := do
  if let some (d,tail) := literal xs then return (.datum d,tail)
  access s xs

def raises : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: .rp :: xs =>
    blockEnd xs
  | _ => none

def disable (s : Scope) : Reader Action
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word ref ::
      .comma :: .text k :: .comma :: .lc :: .word "writable" :: .colon ::
      .word "false" :: .rc :: .rp :: .semi :: xs => do
    guard (captured s ref ∧ Key.string k = Objects.RegExpExec.lastKey)
    return (.disable ref,xs)
  | _ => none

def command (s : Scope) : Reader Action
  | .word name :: .question :: .semi :: xs
  | .word name :: .word "+=" :: .decimal 1 :: .semi :: xs => do
    guard (captured s name)
    return (.bump name,xs)
  | .word id :: .gt :: xs => do
    guard (captured s id)
    let (v,.semi :: tail) ← value s xs | none
    return (.assign id v,tail)
  | .word name :: .dot :: .word prop :: .gt :: xs => do
    let (v,.semi :: tail) ← value s xs | none
    return (.store (← reference s name) (← property prop) v,tail)
  | .word "if" :: .lp :: .word name :: .equal true false :: xs => do
    guard (captured s name)
    let (d,.rp :: .lc :: tail) ← literal xs | none
    return (.failIf name d,← raises tail)
  | xs => disable s xs

def body (s : Scope) : Nat → Reader Body
  | _,.rc :: xs => some (⟨[],.give (.datum .undef)⟩,xs)
  | _,.word "return" :: xs => do
    let (v,tail) ← value s xs
    return (⟨[],.give v⟩,← blockEnd tail)
  | n+1,ts => do
    if let some tail := raises ts then return (⟨[],.raise⟩,tail)
    let (step,xs) ← command s ts
    let (rest,tail) ← body s n xs
    return (⟨step :: rest.actions,rest.result⟩,tail)
  | _,_ => none

end JsProof.Test262.RegExpClosures.Parser
