import Test262TemporalInfinity
import Test262TemporalConstructorEvents
import Test262IteratorFragments

/-!
Distinguish each call to the observer factory from a zero-argument closure returning a calendar string. The source expression for a negative infinity includes its own unary minus.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)

inductive Scalar where
  | finite (n : Nat)
  | inf (sign : Sign)
  deriving Lean.ToExpr

def Scalar.number : Scalar → Number
  | .finite n => .ofNat n
  | .inf sign => sign.number

inductive Arg where
  | plain (x : Scalar)
  | observer (x : Scalar) (label : Text)
  | calendar
  deriving Lean.ToExpr

structure Row where
  description : Text
  factories : List Arg
  expected : List Text
  deriving Lean.ToExpr

structure Direct where
  family : Family
  args : List Arg
  deriving Lean.ToExpr

structure Program where
  first : List Direct
  rows : List Row
  target : Family
  deriving Lean.ToExpr

inductive Piece where
  | direct (d : Direct)
  | opening
  | row (r : Row)
  | loop (f : Family)
  deriving Lean.ToExpr

namespace Read

def scalar : Reader Scalar
  | ⟨.js (.number n),_⟩::ts => some (.finite n,ts)
  | ⟨.js (.word "Infinity"),_⟩::ts => some (.inf .pos,ts)
  | ⟨.js .minus,_⟩::⟨.js (.word "Infinity"),_⟩::ts => some (.inf .neg,ts)
  | _ => none

def iso (ts : Tokens) : Option Tokens := take [.str (ascii "iso8601")] ts

def plain : Reader Arg := fun ts => do
  if let some t := iso ts then return (.calendar,t)
  let (s,t) ← scalar ts
  return (.plain s,t)

def closure : Reader Arg := fun ts => do
  if let some t := take [.lp,.rp] ts then return (.calendar,← iso (← arrow t))
  let (s,t) ← scalar (← take [.word "O",.lp] ts)
  let (label,t) ← string (← take [.comma] t)
  return (.observer s label,← take [.rp] t)

def args (factory : Bool) : Nat → Reader (List Arg)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (a,t) ← (if factory then closure else plain) ts
    if let some t := take [if factory then .rb else .rp] t then return ([a],t)
    let (as,t) ← args factory n (← take [.comma] t)
    return (a::as,t)

def ctor : Reader Family := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] ts
  let (f,t) ← family (← take [.word "new"] (← arrow t))
  return (f,← take [.lp] t)

def direct (ts : Tokens) : Option Piece := do
  let (f,t) ← ctor ts
  let (as,t) ← args false 10 t
  let [] ← take [.rp,.semi] t | none
  return .direct ⟨f,as⟩

end Read

end JsProof.Test262.TemporalConstructorInfinity
