import Test262SmStrictSyntaxShell

/-!
Read class declarations and inferred bindings, an array loop with six assertions and deepEqual, then direct eval attempts in the arrow callbacks. Inner source must be consumed separately, including computed brackets, accessor arities and both expression delimiters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)


def same := take [.word "assert",.dot,.word "sameValue",.lp]
def endCheck (t : Tokens) := do finish (← take [.rp] t)
def throws (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  take [.arrow] (← tight t)

-- The raw and cooked units are identical on this narrower multiline
-- fragment. CR, escapes, interpolation and non-ASCII require other rules.
def template : List Char → Option (Text × List Char)
  | [] => none
  | '\u0060'::cs => some ([],cs)
  | c::cs => do
    guard (c.toNat < 128 && c != '\r' && c != '\\' && c.toNat != 36)
    let (s,tail) ← template cs
    pure (c.toNat::s,tail)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  if c = '\u0060' then do
    let (s,t) ← template cs
    pure (.symbol (.str s),t)
  else SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Goal where
  writable : Bool
  configurable : Bool
  enumerable : Bool
  extensible : Bool
  deriving Lean.ToExpr

structure Data where
  writable : Bool
  configurable : Bool
  enumerable : Bool
  deriving Lean.ToExpr

structure Program where
  goal : Goal
  data : Data
  attempts : List Text
  deriving Lean.ToExpr

def classBody : List Lexeme :=
  [.lc,.word "constructor",.lp,.rp,.lc,.rc]

def opening : List Lexeme :=
  [.word "class",.word "a"] ++ classBody ++ [.rc,.word "let",.word "b",.eq,.word "class"] ++
    classBody ++ [.rc,.semi,.word "for",.lp,.word "let",.word "test",.word "of",.lb,.word "a",
    .comma,.word "b",.rb,.rp,.lc,.word "var",.word "protoDesc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "test",.comma,.str (ascii "prototype"),.rp,.semi]

def descriptorTest (x : String) (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.word "protoDesc",.dot,.word x,.comma] (← same t))
  pure (b,← endCheck t)

def rhs : List Lexeme := [.word "Object",.dot,.word "prototype"]
def testObject (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "prototype",.eq,.word "protoDesc",.dot,.word "value",.semi] t
  let t ← endCheck (← take [.word "typeof",.word "prototype",.comma,.str (ascii "object")] (← same t))
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "prototype",.rp,.comma] (← same t)
  endCheck (← take rhs t)

def desired : List Lexeme := [.word "var",.word "desiredPrototype",.eq,.lc,.rc,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "desiredPrototype",.comma,
    .str (ascii "constructor"),.comma,.lc]

def field (x : String) (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.word x,.colon] t)
  pure (b,← take [.comma] t)

def closing : List Lexeme := [.word "value",.colon,.word "test",.rc,.rp,.semi,
  .word "assert",.dot,.word "deepEqual",.lp,.word "prototype",.comma,.word "desiredPrototype",.rp,.semi,.rc]

def attempts : Nat → Tokens → Option (List Text)
  | 0,t => do guard t.isEmpty;pure []
  | n+1,t => do
    let t ← throws t
    let (s,t) ← textToken (← take [.word "eval",.lp] t)
    let t ← endCheck (← take [.rp] t)
    pure (s::(← attempts n t))

def parse (t : Tokens) : Option Program := do
  let (w,t) ← descriptorTest "writable" (← take opening t)
  let (c,t) ← descriptorTest "configurable" t
  let (e,t) ← descriptorTest "enumerable" t
  let t ← same (← testObject t)
  let (ext,t) ← booleanToken (← take [.word "Object",.dot,.word "isExtensible",.lp,.word "prototype",
    .rp,.comma] t)
  let t ← take desired (← endCheck t)
  let (w',t) ← field "writable" t
  let (c',t) ← field "configurable" t
  let (e',t) ← field "enumerable" t
  pure ⟨⟨w,c,e,ext⟩,⟨w',c',e'⟩,← attempts 6 (← take closing t)⟩

inductive Change where
  | method | getter | setter
  deriving Lean.ToExpr

structure Trial where
  expression : Bool
  what : Change
  deriving Lean.ToExpr

def trial (t : Tokens) : Option Trial := do
  let (par,t) ← if let some u := take [.lp] t then pure (true,u) else pure (false,t)
  let t ← take classBody (← take [.word "class",.word "a"] t)
  let t ← take [.semi,.word "static"] t
  let (kind,t) ← if let some u := take [.word "get"] t then pure (Change.getter,u)
    else if let some u := take [.word "set"] t then pure (Change.setter,u)
    else pure (Change.method,t)
  let t ← take [.lb,.str (ascii "prototype"),.rb,.lp] t
  let t ← match kind with
    | .setter => take [.word "x"] t
    | _ => some t
  let t ← take [.rp,.lc,.rc,.rc] t
  let t ← if par then take [.rp] t else some t
  guard t.isEmpty
  pure ⟨par,kind⟩

def decode (s : Text) := do trial (← SmStrictSyntax.tokens s)
def Parsed (s : Text) (a : Trial) := ∃ t, SmStrictSyntax.Spelled s t ∧
  SmStrictSyntax.tokens s = some t ∧ trial t = some a

theorem decode_iff {s a} : decode s = some a ↔ Parsed s a := by
  constructor
  · intro ok
    obtain ⟨_,scan,read⟩ := unpack ok
    exact ⟨_,SmStrictSyntax.spelled scan,scan,read⟩
  · rintro ⟨_,_,scan,read⟩
    exact repack scan read

end JsProof.Test262.SmClassPrototype
