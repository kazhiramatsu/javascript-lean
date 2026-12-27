import Test262RadixCall
import Test262BinaryLex
import Test262ProtoRealmTerms

/-!
Two adjacent points following a decimal integer split between the end
of the NumericLiteral and property access. A lone point immediately
followed by the method name must not silently turn into property access.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix
open Values
open JsProof.Test262.Runtime (Input)
abbrev Tokens := Runtime.Tokens

namespace Lex
def whole : Input → Input × Input
  | [] => ([],[])
  | x::xs =>
    if digit x then
      let (ds,tail) := whole xs
      (x::ds,tail)
    else ([],x::xs)

theorem keeps (cs : Input) : (whole cs).1 ++ (whole cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [whole]
    split
    · exact congrArg (c :: ·) ih
    · rfl

def read (line : Bool) (c : Char) (cs : Input) : Option (Runtime.Lex.Part × Input) :=
  if digit c then
    match whole cs with
    | (ds,'.'::'.'::more) =>
      some (.symbol (.word (String.ofList (c::ds ++ ['.']))),'.'::more)
    | _ => Numeral.Scanner.read line c cs
  else BinaryScript.Lex.read line c cs

theorem points (line : Bool) (start : digit c = true)
    (cut : whole cs = (ds,'.'::'.'::more)) :
    read line c cs =
      some (.symbol (.word (String.ofList (c::ds ++ ['.']))),'.'::more) ∧
    c::cs = (c::ds ++ ['.']) ++ '.'::more := by
  have h := keeps cs
  rw [cut] at h
  refine ⟨by rw [read, start,cut]; rfl,?_⟩
  rw [← h,List.append_assoc]
  rfl

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read
end Lex

def lexAll (body : String) : JsProof.Result Tokens :=
  match Lex.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported radix script"

theorem lexed {body ts} (lex : lexAll body = .ok ts) :
    Lex.Scanned false (bytes body) ts := by
  unfold lexAll at lex
  split at lex
  next scanned => cases lex; exact Numeral.Scanner.Stream.sound scanned
  · cases lex

namespace Read
open ProtoRealm.Read (take word)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def primitive : Reader Number
  | ⟨.word "NaN",_⟩ :: t => some (.nan,t)
  | ⟨.word "Infinity",_⟩ :: t => some (.posInfinity,t)
  | ⟨.word "Number",_⟩ :: ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: t => do
    match key with
    | "NaN" => return (.nan,t)
    | "POSITIVE_INFINITY" => return (.posInfinity,t)
    | "NEGATIVE_INFINITY" => return (.negInfinity,t)
    | _ => none
  | ⟨.word spelling,_⟩ :: t => do
    let n ← Numeral.value true ((bytes spelling).map Char.toNat)
    return (n,t)
  | _ => none

def number : Reader Number
  | ⟨.minus,_⟩ :: t => do
    let (n,t) ← primitive t
    return (n.negate,t)
  | ⟨.plus,_⟩ :: t => primitive t
  | t => primitive t

def argument : Reader Argument
  | ⟨.rp,_⟩ :: t => some (.omitted,t)
  | ⟨.word "undefined",_⟩ :: ⟨.rp,_⟩ :: t => some (.undefined,t)
  | ⟨.word "null",_⟩ :: ⟨.rp,_⟩ :: t => some (.null,t)
  | t => do
    let (n,t) ← number t
    return (.numeric n,← take [.rp] t)

def target : Reader Target
  | ⟨.word "Number",_⟩ :: ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: t => some (.prototype,t)
  | ⟨.lp,_⟩ :: ⟨.word "new",_⟩ :: t => do
    let t ← take [.word "Number",.lp] t
    if let some t := take [.rp,.rp] t then return (.constructed .posZero,t)
    let (n,t) ← number t
    return (.constructed n,← take [.rp,.rp] t)
  | ⟨.lp,_⟩ :: t => do
    let (n,t) ← number t
    return (.primitive n,← take [.rp] t)
  | t => do
    let (n,t) ← primitive t
    return (.primitive n,t)

def call (ts : Tokens) : Option (Target × Argument × Tokens) := do
  let (x,t) ← target ts
  let (r,t) ← argument (← take [.dot,.word "toString",.lp] t)
  return (x,r,t)

end Read
end JsProof.Test262.NumberRadix
