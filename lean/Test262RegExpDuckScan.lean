import Test262RegExpExecMatrixRead
import Test262RegExpArrowScan

/-! One closed production per physical line. An ellipsis is a single
punctuator, as are the short-circuit and arrow operators. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDuck
open TypedArrayBrands (Tokens)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '.','.' :: '.' :: tail => some (.word "...",3,tail)
  | _,_ => RegExpGuardScan.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def lex (s : String) : Option Tokens := do
  let cs := bytes s
  guard (!cs.contains '\n' && StringLiteralScan.compatible cs)
  let ts ← scan 0 false [] s.utf8ByteSize cs
  guard (RegExpArrowScan.permitted ts)
  return ts.map Lex.Token.kind

theorem no_rest_gap (s : String) (line : Bool) :
    atom line '.' (' ' :: bytes s) ≠ some (.word "...",3,bytes s) := by
  intro bad
  cases bad

inductive Header where
  | start | constructor | create | wrapped | allocate | ending
  | cursor | writable | close | made | exec | save | attempt | forward
  | cleanup | either | store | getter (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def heading : Tokens → Option Header
  | [.word "class",.word "DuckRegExp",.word "extends",.word "RegExp",.lc] =>
    some .start
  | [.word "constructor",.lp,.word "pattern",.comma,.word "flags",.rp,.lc] =>
    some .constructor
  | [.word "return",.word "Object",.dot,.word "create",.lp,.word "DuckRegExp",.dot,
      .word "prototype",.comma,.lc] => some .create
  | [.word "regExp",.colon,.lc] => some .wrapped
  | [.word "value",.colon,.word "new",.word "RegExp",.lp,.word "pattern",.comma,
      .word "flags",.rp] => some .allocate
  | [.rc,.comma] => some .ending
  | [.word "lastIndex",.colon,.lc] => some .cursor
  | [.word "value",.colon,.decimal 0,.comma,.word "writable",.colon,.word "true",.comma,
      .word "enumerable",.colon,.word "false",.comma,.word "configurable",.colon,
      .word "false"] => some .writable
  | [.rc] => some .close
  | [.rc,.rp,.semi] => some .made
  | [.word "exec",.lp,.word "...",.word "args",.rp,.lc] => some .exec
  | [.word "this",.dot,.word "regExp",.dot,.word "lastIndex",.gt,.word "this",.dot,
      .word "lastIndex",.semi] => some .save
  | [.word "try",.lc] => some .attempt
  | [.word "return",.word "this",.dot,.word "regExp",.dot,.word "exec",.lp,.word "...",
      .word "args",.rp,.semi] => some .forward
  | [.rc,.word "finally",.lc] => some .cleanup
  | [.word "if",.lp,.word "this",.dot,.word "global",.word "||",.word "this",.dot,
      .word "sticky",.rp] => some .either
  | [.word "this",.dot,.word "lastIndex",.gt,.word "this",.dot,.word "regExp",.dot,
      .word "lastIndex",.semi] => some .store
  | [.word "get",.word f,.lp,.rp,.lc,.word "return",.word "this",.dot,.word "regExp",
      .dot,.word g,.semi,.rc] => if f = g then some (.getter f) else none
  | _ => none

end JsProof.Test262.RegExpDuck
