import Test262ObjectBoxLex
import Test262ModuleSource
import Test262ObjectValues
import Test262ModuleNamespaceKeys
import Test262LiveTerms
import Test262RealmNames

/-!
ECMA-262 (2025) §25.5.1.1 and ECMA-404. The data file has its own
lexical grammar. JSON permits four whitespace bytes and requires double
quotes. A decimal has a required integer part, optional fraction and
optional exponent. Retain the minus sign even for zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects

theorem acceptedGuard {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> first | rfl | contradiction

namespace Data
abbrev Input := List Char
abbrev Reader (α : Type) := Input → Option (α × Input)

def trim (cs : Input) : Input := cs.dropWhile whitespace

-- The common UTF-8 decoder accepts additional JS escape forms. Filter
-- the escape introducer before decoding, even inside a property key.
def allowed (c : Char) (tail : Input) : Bool :=
  if c == '\\' then
    match tail with
    | 'u' :: '{' :: _ => false
    | tag :: _ => ['"', '\\', '/', 'b', 'f', 'n', 'r', 't', 'u'].contains tag
    | [] => false
  else decide (32 ≤ c.toNat) && c != '"'

def string : Nat → Reader Text
  | 0,_ | _,[] => none
  | n+1,c::cs => if c = '"' then some ([],cs) else do
    guard (allowed c cs)
    let (units,width) ← Text.chunk c cs
    let (after,rest) ← string n (cs.drop width)
    return (units ++ after,rest)

inductive Characters : Input → Text → Input → Prop where
  | endQuote : Characters ('"'::cs) [] cs
  | next : allowed c cs = true → Text.chunk c cs = some (part,k) →
      Characters (cs.drop k) after rest → Characters (c::cs) (part ++ after) rest

theorem string_sound {n cs text rest} (ok : string n cs = some (text,rest)) :
    Characters cs text rest := by
  induction n generalizing cs text with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok
    | cons c cs =>
      rw [string] at ok
      split at ok
      · next h => subst c; cases ok; exact .endQuote
      · obtain ⟨_,g,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨⟨part,k⟩,decoded,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨⟨tail,left⟩,body,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        exact .next (acceptedGuard g) decoded (ih body)

open ObjectBox.Scanner (digits magnitude)

structure DecimalParts where
  negative : Bool
  coefficient : Nat
  exponent : Int
  deriving Repr, DecidableEq

def exponent : Reader Int
  | 'e' :: tail | 'E' :: tail => do
    let (negative,t) := match tail with
      | '-'::t => (true,t)
      | '+'::t => (false,t)
      | t => (false,t)
    let (ds,t) := digits t
    guard (!ds.isEmpty && ds.length ≤ 6)
    let n : Int := .ofNat (magnitude 0 ds)
    return (if negative then -n else n,t)
  | t => some (0,t)

def fraction : Reader Input
  | '.'::cs => do
    let (ds,tail) := digits cs
    guard (!ds.isEmpty)
    return (ds,tail)
  | t => some ([],t)

def decimal (cs : Input) : Option (DecimalParts × Input) := do
  let (neg,cs) := match cs with
    | '-'::t => (true,t)
    | t => (false,t)
  let c::t := cs | none
  guard (digit c)
  let (xs,t) := digits t
  guard (c != '0' || xs.isEmpty)
  let (ys,t) ← fraction t
  guard (xs.length + ys.length < 20)
  let (e,t) ← exponent t
  return (⟨neg,magnitude (c.toNat-48) (xs ++ ys),e - .ofNat ys.length⟩,t)

def number (cs : Input) : Option (Number × Input) := do
  let (p,t) ← decimal cs
  let x ← Decimal.ofParts p.negative p.coefficient p.exponent
  return (x,t)

theorem rounded {cs x t} (ok : number cs = some (x,t)) :
    ∃ p, decimal cs = some (p,t) ∧
      Decimal.Rounded p.negative (Decimal.parts p.coefficient p.exponent).1
        (Decimal.parts p.coefficient p.exponent).2 x := by
  unfold number at ok
  obtain ⟨⟨p,tail⟩,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,round,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨p,read,((Decimal.ofParts_iff _ _ _ _).mp round).2.2⟩

end Data

end JsProof.Test262.ModuleJSON
