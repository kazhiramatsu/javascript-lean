import Test262StringCallbackLogRun

/-! Require contiguous dots for both the rest formal and its array
spread. Resolve every binding used by the logging function before
accepting the subsequent result and array assertions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.StringCallbackLog.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open BigIntMethod.Parser (blockEnd close)

def joined : Lex.Tokens → Bool
  | [] => true
  | ⟨.dot,i,_⟩ :: ⟨.dot,j,_⟩ :: ⟨.dot,k,_⟩ :: rest =>
    decide (i+1 = j ∧ j+1 = k) && joined rest
  | _ :: rest => joined rest

def fresh : List String → Bool
  | [] => true
  | x :: xs => Realm.scriptIdentifier x && !xs.contains x && fresh xs

def thisRef : Reader String
  | .word "var" :: .word id :: .gt :: .lp :: .word "function" :: .lp :: .rp :: .lc ::
      .word "return" :: .word "this" :: tail => do
    let .rp :: .lp :: .rp :: .semi :: xs ← blockEnd tail | none
    return (id,xs)
  | _ => none

def empty : Reader String
  | .word "var" :: .word id :: .gt :: .lb :: .rb :: .semi :: tail => some (id,tail)
  | _ => none

def log (calls args : String) : Tokens → Option Tokens
  | .word id :: .dot :: .word "push" :: .lp :: .lb :: .word "this" :: .comma ::
      .dot :: .dot :: .dot :: .word bind :: .rb :: .rp :: .semi :: tail => do
    guard (id = calls ∧ bind = args)
    return tail
  | _ => none

def closure (calls : String) : Reader (String × String × Text)
  | .word "var" :: .word id :: .gt :: .word "function" :: .lp :: .dot :: .dot ::
      .dot :: .word rest :: .rp :: .lc :: xs => do
    let .word "return" :: .text s :: tail ← log calls rest xs | none
    let .semi :: more ← blockEnd tail | none
    return ((id,rest,s),more)
  | _ => none

def boxed : Reader (String × Text)
  | .word "var" :: .word id :: .gt :: .word "new" :: .word "String" :: .lp ::
      .text s :: .rp :: .semi :: xs => some ((id,s),xs)
  | _ => none

def applyMethod (receiver pattern callback : String) :
    Reader (String × Objects.Strings.Replacement.Mode)
  | .word "var" :: .word id :: .gt :: .word obj :: .dot :: .word method :: .lp ::
      .word search :: .comma :: .word body :: .rp :: .semi :: xs => do
    guard (obj = receiver ∧ search = pattern ∧ body = callback)
    return ((id,← StringReplace.method method),xs)
  | _ => none

def size (calls : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .dot ::
      .word "length" :: .comma :: .decimal n :: xs => do
    guard (name = calls ∧ n ≤ Objects.Arrays.maxLength)
    return (n,← close none xs)
  | _ => none

def result (name : String) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual :: .comma ::
      .text goal :: xs => do
    guard (name = actual)
    return (goal,← close none xs)
  | _ => none

end JsProof.Test262.StringCallbackLog.Parser
