import Test262IntlCaseDottedLex

/-!
Read every loop, literal, operator and diagnostic expression. Require
a same-line expression after each return and the three exact contexts.
The hexadecimal numeric literals are tokens, never joined after lexing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values


def ascii (k : String) : Text := (bytes k).map Char.toNat
open IntlNumeral.Read (text rows)

open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)
def sameValue : Words := [.word "assert",.dot,.word "sameValue",.lp]

structure Body (Trial : Type) where
  initial : Trial
  second : Trial
  entries : List Text
  count : Nat
  deriving Lean.ToExpr, Repr

def table : Words := [.word "softDotted"]
def item : Words := table ++ [.lb,.word "i",.rb]
def upper (l : String) : Words := [.dot,.word "toLocaleUpperCase",.lp,.str (ascii l),.rp]

def iteration (middle : Text) (ts : Tokens) : Option Tokens := do
  let extra : Words := if middle.isEmpty then [] else [.plus,.str middle]
  let (a,t) ← text (← take ([.word "for",.lp,.word "var",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<"] ++ table ++ [.dot,.word "length",.semi,.increment,
    .word "i",.rp,.lc] ++ sameValue ++ [.lp] ++ item ++ [.plus,.str (middle ++ [0x307]),.rp] ++
    upper "lt" ++ [.comma] ++ item ++ upper "und" ++ extra ++ [.comma]) ts)
  let (b,t) ← text (← take ([.plus,.word "charInfo",.lp] ++ item ++ [.rp,.plus]) t)
  guard (a.length + b.length ≤ 1024)
  take [.rp,.semi,.rc] t

def read {Trial : Type} (row : Reader Trial) (ts : Tokens) : Option (Body Trial) := do
  let (one,t) ← row ts
  let (two,t) ← row t
  let (xs,t) ← rows text 64 (← take ([.word "var"] ++ table ++ [.eq,.lb]) t)
  let ⟨.number n,_⟩::t ← take ([.semi] ++ sameValue ++ table ++
    [.dot,.word "length",.comma]) t | none
  let (_,t) ← text (← take [.comma] t)
  let t ← diagnostic (← take [.rp,.semi] t)
  let [] ← iteration [0xd800,0xddfd] (← iteration [0x323] (← iteration [] t)) | none
  return ⟨one,two,xs,n⟩
end JsProof.Test262.IntlCaseDotted
