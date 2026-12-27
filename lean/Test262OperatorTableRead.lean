import Test262BinaryLex
import Test262ConstantNumbers
import Test262ProtoRealmTerms
import Test262OperatorLoop

/-!
Only strict-safe identifiers and numeric spellings are admitted in
either Script. A table index has one or two decimal digits without a
leading zero. A line break before a new declaration, a plain assignment
or the loop can end a setup statement by ASI.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable
open Values
abbrev Tokens := Runtime.Tokens
abbrev lexAll := BinaryScript.lexAll

namespace Read
open ProtoRealm.Read (take word)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def localName (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (identifier x)
  return (x,t)

def numeral (s : String) := Numeral.value true ((bytes s).map Char.toNat)

theorem both_modes {s : String} {n : Number} (h : numeral s = some n) (strict : Bool) :
    Numeral.Denotes strict ((bytes s).map Char.toNat) n := by
  have v := Numeral.value_iff.mp h
  cases strict
  · exact Numeral.strict_implies_sloppy v
  · exact v

def atom : Reader Number
  | ⟨.word "Math",_⟩ :: ⟨.dot,_⟩ :: ⟨.word x,_⟩ :: t => do
    return ((← Constants.math x).value,t)
  | ⟨.word "Infinity",_⟩ :: t => some (.posInfinity,t)
  | ⟨.word "NaN",_⟩ :: t => some (.nan,t)
  | ⟨.word s,_⟩ :: t => do return (← numeral s,t)
  | _ => none

def value : Reader Number
  | ⟨.plus,_⟩ :: t => atom t
  | ⟨.minus,_⟩ :: t => do
    let (n,t) ← atom t
    return (n.negate,t)
  | t => atom t

def index : List Char → Option Nat
  | [x] => if digit x then some (x.toNat - 48) else none
  | [x,y] =>
    if digit x && x != '0' && digit y then
      some ((x.toNat-48)*10 + (y.toNat-48))
    else none
  | _ => none

def endStmt : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: ts => some ts
  | t@(⟨.word x,true⟩ :: _) =>
    if x == "var" || x == "for" || identifier x then some t else none
  | _ => none

def init : Reader Setup
  | ⟨.word "var",_⟩ :: ts => do
    let (x,t) ← localName ts
    let t ← take [.eq] t
    if let some t := take [.lb,.rb] t then return (.array x,← endStmt t)
    if let some t := take [.word "new",.word "Array",.lp,.rp] t then
      return (.array x,← endStmt t)
    let (n,t) ← value t
    return (.scalar x n,← endStmt t)
  | ts => do
    let (x,t) ← localName ts
    let (key,t) ← word (← take [.lb] t)
    let i ← index (bytes key)
    let (n,t) ← value (← take [.rb,.eq] t)
    return (.write x i n,← endStmt t)

def initial : Nat → Reader (List Setup)
  | 0,_ => none
  | _+1,t@(⟨.word "for",_⟩ :: _) => some ([],t)
  | fuel+1,t => do
    let (s,t) ← init t
    let (ss,t) ← initial fuel t
    return (s::ss,t)

def loop (ts : Tokens) : Option (Loop × Tokens) := do
  let (i,t) ← localName (← take [.word "for",.lp,.word "var"] ts)
  let (x,t) ← localName (← take [.eq,.word "0",.semi,.word i,.word "<"] t)
  let (limit,t) := match take [.dot,.word "length"] t with
    | some rest => (Limit.length x,rest)
    | none => (Limit.variable x,t)
  let ⟨.increment,false⟩ :: t ← take [.semi,.word i] t | none
  return (⟨i,limit⟩,← take [.rp,.lc] t)

def ref (ts : Tokens) : Option (Ref × Tokens) := do
  let (x,t) ← localName ts
  if let ⟨.lb,_⟩ :: r := t then
    let (i,r) ← localName r
    return (.element x i,← take [.rb] r)
  return (.scalar x,t)

end Read
end JsProof.Test262.OperatorTable
