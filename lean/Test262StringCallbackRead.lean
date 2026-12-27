import Test262StringCallbackRun

/-! Ordinary named function declarations and assertions over literal
string operands. No implicit aliases, global writes or expression
statements are skipped. The mutation-free callback bodies ignore this
and arguments, and a result method closes over no script variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringCallback
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open Values (Text)
open Objects.Strings.Replacement (Mode)

def raising : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs => blockEnd xs
  | _ => none

def converter : Reader Behavior
  | .word "return" :: .word "Symbol" :: .lp :: .rp :: xs => do
    return (.symbol,← blockEnd xs)
  | xs => do return (.convertError,← raising xs)

def behavior : Reader Behavior
  | .word "return" :: .lc :: .word "toString" :: .lp :: .rp :: .lc :: xs => do
    let (b,.rc :: more) ← converter xs | none
    return (b,← blockEnd more)
  | .word "return" :: .text text :: xs => do return (.fixed text,← blockEnd xs)
  | xs => do return (.raise,← raising xs)

def method : String → Option Mode
  | "replace" => some .once
  | "replaceAll" => some .all
  | _ => none

def error : String → Option Expected
  | "Test262Error" => some .harness
  | "TypeError" => some .typeError
  | _ => none

def expression : Reader (String × Mode × Text × Text)
  | .text s :: .dot :: .word m :: .lp :: .text q :: .comma :: .word name :: .rp ::
      tail => do return ((name,← method m,s,q),tail)
  | _ => none

def assertion : Reader Action
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word exception :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((name,m,s,q),tail) ← expression xs
    return (⟨name,m,s,q,← error exception⟩,← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((name,m,s,q),.comma :: .text result :: tail) ← expression xs | none
    return (⟨name,m,s,q,.text result⟩,← close none tail)
  | _ => none

def read (defs : Definitions) (rev : List Action) : Nat → Tokens → Option Program
  | _,[] => if rev.isEmpty then none else some ⟨defs.reverse,rev.reverse⟩
  | n+1,.word "function" :: .word name :: .lp :: .rp :: .lc :: ts => do
    guard (Realm.scriptIdentifier name && !defs.any (fun d => d.1 == name))
    let (b,xs) ← behavior ts
    read ((name,b) :: defs) rev n xs
  | n+1,ts => do
    let (a,xs) ← assertion ts
    guard (defs.any (fun d => d.1 == a.name))
    read defs (a :: rev) n xs
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read [] [] ts.length (ts.map (·.kind))

end JsProof.Test262.StringCallback
