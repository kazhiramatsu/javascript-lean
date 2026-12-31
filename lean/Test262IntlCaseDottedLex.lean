import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Contiguous <<, < and the three hexadecimal constants. The helper
body checks all branches including the same-line expressions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values



open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '<','<'::t => some (.symbol (.word "<<"),t)
  | '<',t => some (.symbol (.word "<"),t)
  | '0','x'::'1'::'0'::'0'::'0'::'0'::t => some (.symbol (.number 65536),t)
  | '0','x'::'D'::'8'::'0'::'0'::t => some (.symbol (.number 55296),t)
  | '0','x'::'D'::'C'::'0'::'0'::t => some (.symbol (.number 56320),t)
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next


def ret (ts : Tokens) : Option Tokens := do
  let t ← take [.word "return"] ts
  let ⟨_,false⟩::_ := t | none
  return t

def code (i : Nat) : Words :=
  [.word "ch",.dot,.word "charCodeAt",.lp,.number i,.rp]

def render (w : Words) : Words := [.word "hexString",.lp] ++ w ++ [.rp]

def diagnostic (ts : Tokens) : Option Tokens := do
  let t ← ret (← take [.word "function",.word "charInfo",.lp,.word "ch",.rp,.lc,
    .word "function",.word "hexString",.lp,.word "n",.rp,.lc,.word "var",.word "s",
    .eq,.word "n",.dot,.word "toString",.lp,.number 16,.rp,.dot,.word "toUpperCase",
    .lp,.rp,.semi] ts)
  let t ← ret (← take [.str [48,48,48,48],.dot,.word "slice",.lp,.word "s",.dot,
    .word "length",.rp,.plus,.word "s",.semi,.rc,.word "if",.lp,.word "ch",.dot,
    .word "length",.same,.number 1,.rp,.lc] t)
  let u : Words := [.str [85,43],.plus]
  let t ← ret (← take (u ++ render (code 0) ++ [.semi,.rc,.word "var",.word "high",.eq] ++
    code 0 ++ [.semi,.word "var",.word "low",.eq] ++ code 1 ++
    [.semi,.word "var",.word "codePoint",.eq,.lp,.lp,.word "high",.word "<<",
     .number 10,.rp,.plus,.word "low",.rp,.plus,.lp,.number 65536,.minus,.lp,
     .number 55296,.word "<<",.number 10,.rp,.minus,.number 56320,.rp,.semi]) t)
  take (u ++ render [.word "codePoint"] ++ [.plus,.str [32,61,32],.plus] ++
    render [.word "high"] ++ [.plus,.str [32],.plus] ++ render [.word "low"] ++
    [.semi,.rc]) t

end JsProof.Test262.IntlCaseDotted
