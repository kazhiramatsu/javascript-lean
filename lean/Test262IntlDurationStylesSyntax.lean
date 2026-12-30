import Test262IntlDurationStylesLex

/-!
The fixed nested-loop grammar uses the same ordered arrays as the command expansion. Decimal lists and string keys retain their own source values. No ignored statement, parameter, trailing argument, sparse element or dynamic template.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open Intl.Duration (Axis)
open Intl.Duration.Styles (Form ordinary)
open PromiseMethod (take Reader)

inductive Program where
  | digits (xs : List (Option Nat))
  | conflict
  | defaults
  | keys (xs : List Text)
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def lit (s : String) := Lexeme.str (ascii s)
def opening : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "DurationFormat",.lp]
def result : List Lexeme := [.dot,.word "resolvedOptions",.lp,.rp]
def assertion : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def loop (name : String) (xs : List String) : List Lexeme :=
  [.word "for",.lp,.word "const",.word name,.word "of",.lb] ++
    (xs.map lit).intersperse .comma ++ [.rb,.rp,.lc]
def assignment (rhs : Lexeme) : List Lexeme :=
  [.word "invalidOptions",.lb,.word "timeUnit",.rb,.eq,rhs,.semi]

def nested (f : Form) : List Lexeme :=
  loop "timeUnit" ((assignUnits f).map Axis.name) ++ assignment (lit f.name) ++ [.rc] ++
  loop "timeUnit" ((checkUnits f).map Axis.name) ++ loop "invalidStyle" (ordinary.map Form.name) ++
  assignment (.word "invalidStyle") ++
  [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ++ opening ++ [.lb,.rb,.comma,.word "invalidOptions",.rp,
    .semi,.rc,.comma,.word ("#" ++ f.name),.rp,.semi,.rc] ++ assignment (lit f.name) ++ [.rc]

def conflict : List Lexeme :=
  [.word "let",.word "invalidOptions",.eq,.lc,.rc,.semi] ++ numericLike.flatMap nested

def hourCheck (k : Axis) : List Lexeme :=
  assertion ++ [.word "opts",.dot,.word k.name,.comma,lit (predicted k).name,
    .comma,.word ("#" ++ k.name),.rp,.semi]

def defaults : List Lexeme :=
  loop "numericLikeStyle" (numericLike.map Form.name) ++
    [.word "var",.word "opts",.eq] ++ opening ++
    [.lb,.rb,.comma,.lc,.word "hours",.colon,.word "numericLikeStyle",.rc,.rp] ++ result ++
    [.semi] ++ trail.flatMap hourCheck ++ [.rc]

def items {α : Type} (item : Lexeme → Option α) : Nat → Reader (List α)
  | _+1,t::⟨.rb,_⟩::ts => do return ([← item t.lexeme],ts)
  | n+1,t::⟨.comma,_⟩::ts => do
    let a ← item t.lexeme
    let (tail,rest) ← items item n ts
    return (a::tail,rest)
  | _,_ => none

def number : Lexeme → Option (Option Nat)
  | .number n => if n ≤ 9 then some (some n) else none
  | .word "undefined" => some none
  | _ => none

def name : Lexeme → Option Text
  | .str k => some k
  | _ => none

end Read

end JsProof.Test262.IntlDurationStyles
