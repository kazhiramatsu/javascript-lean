import Test262StringPrimitiveGuardRows

/-! Match the method, prototype, argument and result references.
There is no implicit semicolon before the next statement on the
same line. A fresh Symbol is passed to the same method at the end. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringPrimitiveGuard
open TypedArrayBrands (Reader Tokens)
open Objects.Strings (Form)
open Values (Text)
abbrev lexAll := StringSubstrScan.lexAll

namespace Parser
open StringSubstrReference.Parser (eat fresh)

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: rest =>
    let ends := match t.kind with | .rc => true | _ => false
    let starts := match t.kind with | .word "let" | .word "assert" => true | _ => false
    let xs := t.kind :: kinds ends rest
    if closed && t.line && starts then .semi :: xs else xs

def method : String → Option Form
  | "isWellFormed" => some .isWellFormed
  | "toWellFormed" => some .toWellFormed
  | _ => none

def replace (names : Bindings) (ts : Tokens) : Option Tokens := do
  let .text body :: .rp :: .semi :: .rc :: .semi :: rest ← eat [.word names.proto,.dot,
    .word "toString",.gt,.word "function",.lp,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp,.word "`"] ts | none
  let _ ← template names.name body
  return rest

def body (table : String) (names : Bindings) (ts : Tokens) :
    Option (Form × String × Template × Tokens) := do
  let .word "let" :: .word result :: .gt :: .word "String" :: .dot :: .word "prototype" ::
    .dot :: .word id :: rest ← replace names ts | none
  guard (fresh [names.proto,names.name,table] result ∧ names.expected ≠ some result)
  let m ← method id
  let tail ← eat [.dot,.word "call",.lp,.word names.name,.rp,.semi,.word "delete",
    .word names.proto,.dot,.word "toString",.semi] rest
  let .word want :: .comma :: .word "`" :: .text msg :: .rp :: .semi :: .rc :: ts ←
    eat [.word "assert",.dot,.word "sameValue",.lp,.word result,.comma] tail | none
  return (m,want,← template names.name msg,ts)

def symbol (m : Form) (ts : Tokens) : Option Text := do
  let .text _ :: .rp :: .semi :: .rc :: .semi :: rest ← eat [.word "Symbol",.dot,
    .word "prototype",.dot,.word "toString",.gt,.word "function",.lp,.rp,.lc,
    .word "throw",.word "new",.word "TypeError",.lp] ts | none
  let tail ← eat [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,
    .word "=>",.word "String",.dot,.word "prototype",.dot,.word m.name] rest
  let [.text msg,.rp,.semi] ← eat [.dot,.word "call",.lp,.word "Symbol",.lp,.rp,
    .rp,.comma,.word "`"] tail | none
  guard (!msg.contains 36)
  return msg

def run : Tokens → Option Program
  | .word "const" :: .word table :: .gt :: .lb :: xs => do
    guard (Realm.scriptIdentifier table)
    let (items,.semi :: ts) ← inputs xs.length xs | none
    guard (!items.isEmpty)
    let (names,rest) ← header table ts
    let (m,want,msg,tail) ← body table names rest
    let rows ← items.mapM (row names want)
    return ⟨m,rows,msg,← symbol m tail⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.run (Parser.kinds false ts)

end JsProof.Test262.StringPrimitiveGuard
