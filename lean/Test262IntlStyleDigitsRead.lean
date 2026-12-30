import ObjectIntlStyleDigits
import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Read complete primitive currency lists and both sides of the strict
conditional. Keep the tested notation and the asserted values separate
from the keys used to initialize the formatters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlStyleDigits
open Values Objects


open Objects.Intl.StyleDigits
open Objects.Intl.Options (ascii)
open PromiseMethod (take Reader)
open IntlNumeral.Read (rows text)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '?' then some (.symbol (.word "?"),cs)
  else PromiseMethod.extra line c cs
def lexAll := IntlLocaleCut.lexAll next
def q (s : String) := Lexeme.str (ascii s)

structure Expected where
  low : Nat
  equal : Text
  other : Nat
  same : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | single (code : Text)
  | grid (forms : List Notation) (codes : List Text) (expected : Expected)
  deriving Repr, Lean.ToExpr

def readForm (ts : Tokens) : Option (Notation × Tokens) := do
  let (x,t) ← text ts
  let n ← [Notation.compact,.scientific,.engineering].find? fun n => decide (ascii n.label = x)
  return (n,t)

def number : Reader Nat
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def introLoop (key : String) : Words :=
  [.word "for",.lp,.word "const",.word key,.word "of",.lb]

def ctor : Words := [.word "Intl",.dot,.word "NumberFormat",.lp]
def data : Words := [.comma,.lc,.word "style",.colon,q "currency",.comma,.word "currency"]
def sameValue : Words := [.word "assert",.dot,.word "sameValue",.lp]
def call : Words := [.word "nf",.dot,.word "resolvedOptions",.lp,.rp]
def declare (key : String) (words : Words) :=
  [.word "const",.word key,.eq] ++ words ++ [.semi]

def single (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "nf",.eq] ++ ctor ++ [.lb,.rb] ++ data ++ [.colon]) ts
  let (c,t) ← text t
  let t ← take [.rc,.rp,.semi] t
  let t ← take (declare "max" (call ++ [.dot,.word "maximumFractionDigits"])) t
  let t ← take (declare "min" (call ++ [.dot,.word "minimumFractionDigits"])) t
  let [] ← take (sameValue ++ [.word "min",.comma,.word "max",.comma,
    q "Currency data not used; maximumFractionDigits should match minimumFractionDigits",.rp,.semi]) t | none
  return .single c

def project (k : String) := declare k [.word "resolvedOptions",.dot,.word k]
def label (k : String) : Words :=
  [.comma,q ("Didn't get correct " ++ k ++ " for "),.plus,.word "currency",.plus,q " in ",.plus,
   .word "notation",.plus,q " notation.",.rp,.semi]

def grid (ts : Tokens) : Option Program := do
  let (ns,t) ← rows readForm 12 (← take (introLoop "notation") ts)
  let (cs,t) ← rows text 12 (← take ([.rp,.lc] ++ introLoop "currency") t)
  let t ← take ([.rp,.lc,.word "let",.word "nf",.eq,.word "new"] ++ ctor ++ [q "en-US"] ++
    data ++ [.comma,.word "notation",.rc,.rp,.semi]) t
  let lo := "minimumFractionDigits"
  let hi := "maximumFractionDigits"
  let t ← take (declare "resolvedOptions" call ++ project lo ++ project hi) t
  let (low,t) ← number (← take (sameValue ++ [.word lo,.comma]) t)
  let (q,t) ← text (← take (label lo ++ sameValue ++ [.word hi,.comma,.word "notation",.word "!=="]) t)
  let (yes,t) ← number (← take [.word "?"] t)
  let (no,t) ← number (← take [.colon] t)
  let [] ← take (label hi ++ [.rc,.rc]) t | none
  return .grid ns cs ⟨low,q,yes,no⟩

def parse (ts : Tokens) : Option Program := single ts <|> grid ts

end JsProof.Test262.IntlStyleDigits
