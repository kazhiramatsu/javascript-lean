import Test262IntlNumberLimitsLex
import ObjectIntlNumberLimitsChoice

/-!
The two named magnitudes are declared in each radix before the
optional BigInt branch. The two signs share the decimal bindings.
A string minus must be concatenated, not applied as a numeric unary
operator. Each comparison's reference and comparison method are exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberLimits
open Values Objects


open Intl.NumberLimits (Side Spelling)
def ascii (s : String) := (bytes s).map Char.toNat
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
def q (s : String) := Lexeme.str (ascii s)

structure Pair where
  high : Nat
  low : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  decimal : Pair
  hex : Pair
  binary : Pair
  octal : Pair
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.pair (p : Program) : Spelling → Pair
  | .decimal | .negative => p.decimal
  | .hex => p.hex
  | .binary => p.binary
  | .octal => p.octal

def Pair.get (p : Pair) : Side → Nat
  | .boundary => p.high
  | .below => p.low

def base : Spelling → Nat
  | .decimal | .negative => 10
  | .hex => 16
  | .binary => 2
  | .octal => 8

def name (r : Spelling) (s : Side) :=
  (if s.expected then "barelyTooBigBase" else "almostTooBigBase") ++ toString (base r)

def nf : Words := [.word "nf",.dot,.word "format",.lp]
def reference (negative : Bool) := if negative then "negInfinityStr" else "infinityStr"

def initial (negative : Bool) : Words :=
  [.word "var",.word (reference negative),.eq] ++ nf ++
    (if negative then [.minus] else []) ++ [.word "Infinity",.rp,.semi]

def creation : Words :=
  [.word "var",.word "nf",.eq,.word "new",.word "Intl",.dot,.word "NumberFormat",
    .lp,.rp,.semi] ++ initial false ++ initial true

def binding (r : Spelling) (s : Side) : Reader Nat := fun ts => do
  let ⟨.number code,_⟩::⟨.semi,_⟩::t ← take [.word "var",.word (name r s),.eq] ts | none
  guard (code % 32 = base r)
  return (code / 32,t)

def pair (r : Spelling) : Reader Pair := fun ts => do
  let (a,t) ← binding r .boundary ts
  let (b,t) ← binding r .below t
  return (⟨a,b⟩,t)

def request (arg : Words) (neg same : Bool) (ts : Tokens) : Option Tokens := do
  let op := if same then "sameValue" else "notSameValue"
  let ⟨.str _,_⟩::t ← take ([.word "assert",.dot,.word op,.lp] ++ nf ++ arg ++
    [.rp,.comma,.word (reference neg),.comma]) ts | none
  take [.rp,.semi] t

def big (neg : Bool) :=
  request ((if neg then [.minus] else []) ++
    [.word "BigInt",.lp,.word (name .decimal .boundary),.rp]) neg false

def compared (r : Spelling) (s : Side) :=
  request ((if r.negativeSign then [q "-",.plus] else []) ++ [.word (name r s)])
    r.negativeSign s.expected

def both (r : Spelling) (ts : Tokens) : Option Tokens := do
  compared r .below (← compared r .boundary ts)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← pair .decimal (← take creation ts)
  let (h,t) ← pair .hex t
  let (b,t) ← pair .binary t
  let (o,t) ← pair .octal t
  let t ← take [.word "if",.lp,.word "typeof",.word "BigInt",.word "!==",q "undefined",
    .rp,.lc] t
  let t ← take [.rc] (← big true (← big false t))
  let t ← both .negative (← both .decimal t)
  let [] ← both .octal (← both .binary (← both .hex t)) | none
  return ⟨x,h,b,o⟩

theorem radixBound (r : Spelling) : base r < 32 := by cases r <;> decide

theorem recover (v : Nat) (r : Spelling) :
    (v*32+base r) % 32 = base r ∧ (v*32+base r) / 32 = v := by
  have bound := radixBound r
  constructor
  · rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt bound]
  · exact Nat.div_eq_of_lt_le (Nat.le_add_right ..)
      ((Nat.succ_mul v 32).symm ▸ Nat.add_lt_add_left bound (v * 32))

end JsProof.Test262.IntlNumberLimits
