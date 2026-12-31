import Test262SmTypedOwnTrace

/-!
Check entire Scripts, including all expected values, each property query, the identity test, and the absence of a sort callback. Messages can only be literal strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOwn
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '!', '=' :: '=' :: tail => some (.symbol (.word "!=="),tail)
  | '>', '=' :: tail => some (.symbol (.word ">="),tail)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  distinct : Bool
  copy : Bool
  subarray : Bool
  set : Bool
  first : Text
  second : Text
  native : Nat
  other : Nat
  deriving Lean.ToExpr

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]
def endCheck := take [.rp,.semi]

def message (t : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] t)
  endCheck t

def getProto (x : String) := take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp]

def names (t : Tokens) := take [.word "Object",.dot,.word "getOwnPropertyNames",.lp] t

def root (t : Tokens) : Option (Bool × Tokens) := do
  let t ← getProto "Int8Array" (← take [.word "var",.word "TypedArray",.eq] t)
  let t ← assertion (← take [.semi] t)
  let (distinct,t) ← booleanToken (← take [.word "TypedArray",.word "!==",.word "Function",.dot,
    .word "prototype",.comma] t)
  let t ← getProto "TypedArray" (← assertion (← message t))
  let t ← message (← take [.comma,.word "Function",.dot,.word "prototype"] t)
  let t ← message (← take [.word "TypedArray",.dot,.word "prototype",.dot,
    .word "constructor",.comma,.word "TypedArray"] (← assertion t))
  let t ← names (← take [.word "var",.word "typedArrayProps",.eq] t)
  pure (distinct,← take [.word "TypedArray",.dot,.word "prototype",.rp,.semi] t)

def search (q : Query) (t : Tokens) : Option (Bool × Tokens) := do
  let (s,t) ← textToken (← take [.word "typedArrayProps",.dot,.word "indexOf",.lp] (← assertion t))
  guard (s = q.units)
  let (yes,t) ← booleanToken (← take [.rp,.word ">=",.number 0,.comma] t)
  pure (yes,← endCheck t)

def begin (t : Tokens) : Option Tokens := do
  let t ← take [.word "anyTypedArrayConstructors",.dot,.word "forEach",.lp,.word "function",
    .lp,.word "ctor",.rp,.lc] t
  let t ← endCheck (← take [.comma,.word "TypedArray"] (← getProto "ctor" (← assertion t)))
  let t ← take [.word "var",.word "proto",.eq,.word "ctor",.dot,.word "prototype",.semi] t
  let t ← names (← take [.word "var",.word "props",.eq] t)
  take [.word "proto",.rp,.dot,.word "sort",.lp,.rp,.semi] t

def slot (i : Nat) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← textToken (← take [.word "props",.lb,.number i,.rb,.comma] (← assertion t))
  pure (s,← endCheck t)

def size (t : Tokens) : Option (Nat × Tokens) := do
  let (v,t) ← number (← take [.word "props",.dot,.word "length",.comma] (← assertion t))
  pure (v,← endCheck t)

def parse (t : Tokens) : Option Program := do
  let (d,t) ← root t
  let (a,t) ← search .copyWithin t
  let (b,t) ← search .subarray t
  let (c,t) ← search .set t
  let (u,t) ← slot 0 (← begin t)
  let (v,t) ← slot 1 t
  let (n,t) ← size (← take [.word "if",.lp,.word "ctor",.same,.word "Uint8Array",.rp,.lc] t)
  let (m,t) ← size (← take [.rc,.word "else",.lc] t)
  let t ← getProto "proto" (← assertion (← take [.rc] t))
  let t ← message (← take [.comma,.word "TypedArray",.dot,.word "prototype"] t)
  let [] ← take [.rc,.rp,.semi] t | none
  pure ⟨d,a,b,c,u,v,n,m⟩

end JsProof.Test262.SmTypedOwn
