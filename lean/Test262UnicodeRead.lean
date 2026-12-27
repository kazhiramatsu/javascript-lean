import Test262UnicodeLex

/-!
Closed scripts of uninitialized or integer-initialized var statements,
SameValue assertions and inequalities guarding a throw. Every use of
a computed name passes through the same scalar reader.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode.Read
open Values

inductive Command where
  | declare (key : Text) (value : Option Nat)
  | same (key : Text) (value : Nat)
  | unlessEqual (key : Text) (value : Nat)
  deriving Lean.ToExpr

def trim : Bool → Input → Input
  | _, [] => []
  | true, c :: cs =>
    trim (!(c == '\r' || c == '\n' || c.toNat == 0x2028 || c.toNat == 0x2029)) cs
  | false, '/' :: '/' :: cs => trim true cs
  | false, c :: cs => if whitespace c then trim false cs else c :: cs

def consume : Input → Input → Option Input
  | [], cs => some cs
  | c :: cs, d :: ds => if c == d then consume cs ds else none
  | _, _ => none

def take (word : String) := consume (JsProof.bytes word)

def integer : Input → Option (Nat × Input)
  | [] => none
  | c :: cs => do
    guard (JsProof.digit c)
    let n := c.toNat - 48
    if let d :: rest := cs then
      if JsProof.digit d then
        guard (n != 0)
        return (n * 10 + (d.toNat - 48),rest)
    return (n,cs)

def variableItem (cs : Input) : Option (Command × Input) := do
  let (key,rest) ← binding (← take "var " cs)
  if let ';' :: tail := rest then return (.declare key none,tail)
  let (n,tail) ← integer (← take " = " rest)
  return (.declare key (some n),← take ";" tail)

def assertion (cs : Input) : Option (Command × Input) := do
  let (key,rest) ← binding (← take "assert.sameValue(" cs)
  let (n,tail) ← integer (← take ", " rest)
  return (.same key n,← take ");" tail)

def comparison (cs : Input) : Option (Command × Input) := do
  let (key,rest) ← binding (← take "if (" cs)
  let (n,tail) ← integer (← take " !== " rest)
  let start ← take ") {" tail
  let c :: more ← take "throw new Test262Error('#" (trim false start) | none
  guard ('a' ≤ c && c ≤ 'z')
  let after ← take "');" more
  return (.unlessEqual key n,← take "}" (trim false after))

def readOne (cs : Input) : Option (Command × Input) :=
  match cs with
  | 'v' :: _ => variableItem cs
  | 'a' :: _ => assertion cs
  | 'i' :: _ => comparison cs
  | _ => none

def collect (rev : List Command) : Nat → Input → Option (List Command)
  | 0, _ => none
  | fuel+1, cs => do
    let input := trim false cs
    if input.isEmpty then return rev.reverse
    let (next,rest) ← readOne input
    collect (next::rev) fuel rest

def program (cs : Input) := collect [] 256 cs

def declared : List Command → List Text
  | [] => []
  | .declare key _ :: rest => key :: declared rest
  | _ :: rest => declared rest

end JsProof.Test262.Unicode.Read
