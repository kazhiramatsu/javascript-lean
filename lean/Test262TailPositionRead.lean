import Test262TailPositionLex
import Test262TailPositionRoute

/-!
Read the named function, descending call, strict return site, base increment, helper identifier and assertion as one complete Script. Both positive and skipped branches are represented. A missing semicolon before return needs an actual line break, and throw and return cannot contain a line break before an operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

open FunctionNew.Read (Reader)

namespace Read

def bool : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def simple : Reader Term
  | ⟨.word "null",_⟩::ts => some (.atom .null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.atom .undef,ts)
  | ⟨.word "true",_⟩::ts => some (.atom (.flag true),ts)
  | ⟨.word "false",_⟩::ts => some (.atom (.flag false),ts)
  | ⟨.number 0,_⟩::ts => some (.atom .zero,ts)
  | ⟨.word "f",_⟩::ts => do
    pure (.call,← take [.lp,.word "n",.minus,.number 1,.rp] ts)
  | _ => none

def operator : Reader Op
  | ⟨.comma,_⟩::ts => some (.comma,ts)
  | ⟨.both,_⟩::ts => some (.and,ts)
  | ⟨.word "||",_⟩::ts => some (.or,ts)
  | ⟨.word "??",_⟩::ts => some (.coalesce,ts)
  | _ => none

def expression : Reader Term
  | ⟨.lp,_⟩::ts => do
    let (e,t) ← simple ts
    pure (.group e,← take [.rp] t)
  | ts => do
    let (first,t) ← simple ts
    if let some rest := take [.word "?"] t then
      let (yes,u) ← simple rest
      let (no,v) ← simple (← take [.colon] u)
      return (.conditional first yes no,v)
    if let some (op,rest) := operator t then
      let (right,u) ← simple rest
      return (.binary op first right,u)
    pure (first,t)

def returned : Reader Term := fun ts => do
  let (e,t) ← expression (← start "return" ts)
  pure (e,← take [.semi] t)

def wrap (r : Region) (close : List Lexeme) : Reader Program := fun ts => do
  let (e,t) ← returned ts
  pure (⟨r,e⟩,← take close t)

def test (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← bool (← take [.lp] ts)
  pure (b,← take [.rp] t)

def loopBinding : Reader Binding
  | ⟨.word "var",_⟩::ts => some (.variable,ts)
  | ⟨.word "let",_⟩::ts => some (.lexical,ts)
  | ⟨.word "const",_⟩::ts => some (.constant,ts)
  | _ => none

def indexed : Reader Program := fun ts => do
  let (k,t) ← loopBinding (← take [.lp] ts)
  wrap (.indexed k) [.rc] (← take [.word "x",.eq,.number 0,.semi,.semi,.rp,.lc] t)

def existing : Reader Program := fun ts => do
  let t ← take [.word "x",.semi,.word "for",.lp,.word "x",.eq,.number 0,.semi,
    .word "x",.word "<",.number 1,.semi,.increment,.word "x",.rp,.lc] ts
  wrap (.indexed .existing) [.rc] t

def branch : Reader Program := fun ts => do
  let (b,t) ← test ts
  if let some rest := take [.lc,.rc,.word "else",.lc] t then
    wrap (.branch b false) [.rc] rest
  else wrap (.branch b true) [.rc] (← take [.lc] t)

def casesOf : Reader Program := fun ts => do
  let t ← take [.lp,.number 0,.rp,.lc] ts
  if let some rest := take [.word "default",.colon] t then
    wrap .otherwise [.rc] rest
  else
    let (n,u) ← AsyncFromSync.numberToken (← take [.word "case"] t)
    guard (n ≤ 1)
    let (e,v) ← returned (← take [.colon] u)
    let found := (Values.Number.ofNat n).strictEqual (.ofNat 0)
    if let some rest := take [.word "default",.colon,.rc] v then
      pure (⟨.cases found true,e⟩,rest)
    else pure (⟨.cases found false,e⟩,← take [.rc] v)

def protectedPart : Reader Program := fun ts => do
  let t ← take [.lc] ts
  let handler : List Lexeme := [.word "catch",.lp,.word "err",.rp,.lc]
  let last : List Lexeme := [.word "finally",.lc]
  if let some rest := take [.rc] t then
    if let some u := take (handler ++ [.rc]) rest then
      wrap (.attempt (.finalizer true)) [.rc] (← take last u)
    else wrap (.attempt (.finalizer false)) [.rc] (← take last rest)
  else
    let u ← start "throw" t
    let (e,v) ← returned (← take ([.word "null",.semi,.rc] ++ handler) u)
    let w ← take [.rc] v
    if let some rest := take (last ++ [.rc]) w then
      pure (⟨.attempt (.caught true true),e⟩,rest)
    else pure (⟨.attempt (.caught true false),e⟩,w)

def statement : Reader Program
  | ⟨.lc,_⟩::ts => do
    if let some rest := take [.word "void",.number 0,.semi] ts then
      wrap (.block true) [.rc] rest
    else wrap (.block false) [.rc] ts
  | ⟨.word "do",_⟩::ts => do
    let (e,t) ← returned (← take [.lc] ts)
    let (b,u) ← test (← take [.rc,.word "while"] t)
    pure (⟨.loop true b,e⟩,← finish u)
  | ⟨.word "while",_⟩::ts => do
    let (b,t) ← test ts
    wrap (.loop false b) [.rc] (← take [.lc] t)
  | ⟨.word "for",_⟩::ts => indexed ts
  | ⟨.word "var",_⟩::ts => existing ts
  | ⟨.word "if",_⟩::ts => branch ts
  | ⟨.word "test262",_⟩::ts => do wrap .label [] (← take [.colon] ts)
  | ⟨.word "switch",_⟩::ts => casesOf ts
  | ⟨.word "try",_⟩::ts => protectedPart ts
  | ts => wrap .direct [] ts

def script : Reader Program := fun ts => do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,.lp,.word "function",
    .word "f",.lp,.word "n",.rp,.lc] ts
  let (p,t) ← statement (← CallTail.Read.testZero t)
  pure (p,← take [.rc,.lp,.word "$MAX_ITERATIONS",.rp,.rp,.semi,.word "assert",
    .dot,.word "sameValue",.lp,.word "callCount",.comma,.number 1,.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨q,tail⟩,read,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    cases tail with
    | nil => cases rest; exact read
    | cons _ _ => cases rest
  · intro ok
    rw [parse,ok]
    rfl

end JsProof.Test262.TailPosition
