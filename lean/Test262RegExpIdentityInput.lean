import Test262RegExpIdentityRun

/-! In this language a var read before its declaration is accepted
only when the final declaration has no initializer and introduces
the exact fresh name. Every IIFE has an empty parameter list, body
and argument list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIdentity.Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpUndefined (Form)
open RegExpModifier (Source)
open RegExpCopy.Parser (origin)

def localName (used : List String) := fresh ("RegExp" :: "undefined" :: "arguments" :: "eval" :: used)

def emptyCall : Tokens → Option Tokens
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: .rc :: .rp :: .lp :: .rp :: tail
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .lp :: .rp :: tail => some tail
  | _ => none

def explicit (used : List String) : Reader Form
  | .word "undefined" :: tail => some (.global,tail)
  | .word "void" :: .decimal 0 :: tail => some (.voidZero,tail)
  | ts => do
    if let some tail := emptyCall ts then return (.empty,tail)
    let .word name :: tail := ts | none
    guard (localName used name)
    return (.hoisted name,tail)

def optional (used : List String) : Reader Form
  | .comma :: tail => explicit used tail
  | tail => some (.omitted,tail)

def endOf : Form → Tokens → Bool
  | .hoisted name,[.word "var",.word id,.semi] => name == id
  | .hoisted _,_ => false
  | _,ts => ts.isEmpty

structure Header where
  first : String
  second : String
  source : Source
  flags : Form
  construct : Bool

def head : Reader Header
  | .word "var" :: .word first :: .gt :: ts => do
    guard (localName [] first)
    let (s,.semi :: .word "var" :: .word second :: .gt :: tail) ← origin ts | none
    guard (localName [first] second)
    let (construct,xs) := match tail with
      | .word "new" :: xs => (true,xs)
      | xs => (false,xs)
    let .word "RegExp" :: .lp :: .word old :: xs := xs | none
    guard (old = first)
    let (f,.rp :: .semi :: xs) ← optional [first,second] xs | none
    return (⟨first,second,s,f,construct⟩,xs)
  | _ => none

end JsProof.Test262.RegExpIdentity.Parser
