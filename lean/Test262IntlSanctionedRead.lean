import Test262IntlNumberUnitRead

/-!
Read all invalid examples, percent assertions, options and complete helper loop. Only the two exact interpolations in the diagnostic message are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSanctioned
open Values Objects


open PromiseMethod (take)
open IntlNumeral.Read (text rows template Words)
open IntlNumberUnit.Read (q make fail)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll

structure Program where
  invalid : List Text
  deriving Repr, Lean.ToExpr

namespace Read

def create : Words := make ++ [.lb,.rb,.comma,.lc,.word "style"]

def issue (name : String) (usd : Bool) (ts : Tokens) : Option Tokens := do
  let t ← fail name ts
  let extras := if usd then [.comma,.word "currency",.colon,q "USD"] else ([] : Words)
  take ([.lc] ++ create ++ [.comma,.word "unit"] ++ extras ++
    [.rc,.rp,.rc,.comma,template "{ style: ${style}, unit: ${unit} }",.rp,.semi]) t

def rejected (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← fail "TypeError" ts
  let t ← take ([.lc] ++ create ++ [.colon,q "unit",.comma,.rc,.rp,.rc,.rp,.semi]) t
  let t ← take [.word "for",.lp,.word "const",.word "unit",.word "of",.lb] t
  let (invalid,t) ← rows text 120 t
  guard (!invalid.isEmpty)
  let t ← take [.rp,.lc,.word "for",.lp,.word "const",.word "style",.word "of",.lb,
    .word "undefined",.comma,q "decimal",.comma,q "unit",.rb,.rp,.lc] t
  let t ← issue "RangeError" false t
  let t ← take [.rc,.word "const",.word "style",.eq,q "currency",.semi] t
  let t ← issue "TypeError" false t
  let t ← issue "RangeError" true t
  return (invalid,← take [.rc] t)

def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def options : Words := [.word "nf",.dot,.word "resolvedOptions",.lp,.rp]
def instantiate : Words := [.word "const",.word "nf",.eq] ++ create
def percent : Words := instantiate ++ [.colon,q "percent",.comma,.rc,.rp,.semi] ++
  same ++ options ++ [.dot,.word "style",.comma,q "percent",.rp,.semi] ++
  same ++ [q "unit",.word "in"] ++ options ++ [.comma,.word "false",.rp,.semi] ++
  same ++ options ++ [.dot,.word "unit",.comma,.word "undefined",.rp,.semi]

def start : Words := [.word "function",.word "check",.lp,.word "unit",.rp,.lc]

def bound : Words := start ++ instantiate ++ [.colon,q "unit",.comma,.word "unit",.comma,.rc,.rp,.semi,
  .word "const",.word "options",.eq] ++ options ++ [.semi] ++
  same ++ [.word "options",.dot,.word "style",.comma,q "unit",.rp,.semi] ++
  same ++ [.word "options",.dot,.word "unit",.comma,.word "unit",.rp,.semi,.rc]

def consume (s : String) : Words :=
  [.word "for",.lp,.word "const",.word s,.word "of",.word "units",.rp,.lc]

def visit (s t : String) : Words :=
  [.word "check",.lp,.word s,.plus,q "-per-",.plus,.word t,.rp,.semi]

def loops : Words :=
  [.word "const",.word "units",.eq,.word "allSimpleSanctionedUnits",.lp,.rp,.semi] ++
  consume "simpleUnit" ++ [.word "check",.lp,.word "simpleUnit",.rp,.semi] ++
  consume "simpleUnit2" ++ visit "simpleUnit" "simpleUnit2" ++
  visit "simpleUnit2" "simpleUnit" ++ [.rc,.rc]

end Read

def parse (ts : Tokens) : Option Program := do
  let (invalid,t) ← Read.rejected ts
  let t ← take Read.percent t
  let t ← take Read.bound t
  let [] ← take Read.loops t | none
  return ⟨invalid⟩
end JsProof.Test262.IntlSanctioned
