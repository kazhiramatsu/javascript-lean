import Test262StringReplaceMathCatch
import Test262StringBracedLiteral

/-! Read a restricted sequence of complete physical statements. The
catch block may contain only blank lines and line comments. Digits,
seeds, shift counts and the observed exponent are source inputs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open StringBraced (eat)

def trim : List Char → List Char
  | ' ' :: rest | '\t' :: rest => trim rest
  | rest => rest

def gather (rev : List Char) (acc : List (List Char)) : List Char → List (List Char)
  | [] => (trim rev.reverse :: acc).reverse
  | '\n' :: rest => gather [] (trim rev.reverse :: acc) rest
  | c :: rest => gather (c::rev) acc rest

def lines (source : String) : Option (List (List Char)) := do
  let cs := bytes source
  guard (cs.all (fun c => c == '\t' || c == '\n' || (32 ≤ c.toNat && c.toNat < 127)))
  return (gather [] [] cs).filter fun row => !row.isEmpty && !(eat "//" row).isSome

def exponent : List Char → Option Nat
  | d :: e :: ')' :: ';' :: [] => do
    guard ('1' ≤ d ∧ d ≤ '9' ∧ '0' ≤ e ∧ e ≤ '9')
    return (d.toNat - 48) * 10 + (e.toNat - 48)
  | _ => none

def invocation (name : String) (cs : List Char) : Option (Text × Nat) := do
  let '"' :: tail ← eat name cs | none
  let (s,remaining) ← Text.quoted '"' tail
  let x ← eat ", 1 << " remaining
  return (s,← exponent x)

def assertion (cs : List Char) : Option Nat := do
  let [d,e,')',')',';'] ← eat "assert.sameValue(y.length, Math.pow(2, " cs | none
  exponent [d,e,')',';']

structure Program where
  left : Text × Nat
  right : Text × Nat
  power : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def parse (source : String) : Option Program := do
  let [fn,first,test,grow,ret,blockEnd,a,b,scope,second,call,verify,closeTry,
      handler,third,finalEnd] ← lines source | none
  guard (fn = bytes "function puff(x, n)" ∧ first = ['{'] ∧ test = bytes "while(x.length < n)" ∧
    grow = bytes "x += x;" ∧ ret = bytes "return x.substring(0, n);" ∧ blockEnd = ['}'])
  guard (scope = bytes "try" ∧ second = ['{'] ∧ call = bytes "var y = x.replace(/(.+)/g, rep);" ∧
    closeTry = ['}'] ∧ handler = bytes "catch (e)" ∧ third = ['{'] ∧ finalEnd = ['}'])
  let input ← invocation "var x = puff(" a
  let replacement ← invocation "var rep = puff(" b
  return ⟨input,replacement,← assertion verify⟩

def focus : Program := ⟨([49],20),([36,49],16),36⟩
def check (p : Program) := decide (p = focus)

end JsProof.Test262.StringReplaceMath
