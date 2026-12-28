import Test262KeyOperandLex
import Test262KeyOperandRun

/-! A closed Script fragment. Data-only initializer fields are quoted
keys or identifier names. Method bodies may write one Boolean marker
and return a primitive or a fresh object. No computed names or elisions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.KeyOperand
open Values (Text Datum)

def scalar : Reader Datum
  | .str s :: ts => some (.text s,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .word "true" :: ts => some (.flag true,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .word "null" :: ts => some (.null,ts)
  | .number n 0 :: ts => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),ts)
  | _ => none

def argument : Reader Argument
  | .minus :: .number n p :: ts => some (.decimal true n p,ts)
  | .number n p :: ts => some (.decimal false n p,ts)
  | ts =>
    match scalar ts,ts with
    | some (v,t),_ => some (.data v,t)
    | none,.word x::xs => some (.ref x,xs)
    | _,_ => none

def returns : Reader ResultExpr
  | .lc :: .rc :: ts => some (.record,ts)
  | .lb :: ts => do
    let (v,.rb::xs) ← scalar ts | none
    return (.array v,xs)
  | ts => do let (v,xs) ← scalar ts; return (.datum v,xs)

def body : Reader Body
  | .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (m,more) := match ts with
      | .word x :: .eq :: .word "true" :: .semi :: rest => (some x,rest)
      | _ => (none,ts)
    let .word "return" :: xs := more | none
    let (r,.semi :: .rc :: rest) ← returns xs | none
    return (⟨m,r⟩,rest)
  | _ => none

def entry : Reader FieldValue := fun ts =>
  match body ts with
  | some (b,xs) => some (.function b,xs)
  | none => do let (v,xs) ← scalar ts; return (.scalar v,xs)

def name : Reader Text
  | .word w :: .colon :: ts => some (Assignments.ascii w,ts)
  | .str s :: .colon :: ts => some (s,ts)
  | _ => none

def entries : Nat → Reader (List (Text × FieldValue))
  | 0,_ => none
  | _+1,.rc :: ts => some ([],ts)
  | n+1,ts => do
    let (k,more) ← name ts
    let (v,tail) ← entry more
    match tail with
    | .rc :: xs => return ([(k,v)],xs)
    | .comma :: xs =>
      let (xs,rest) ← entries n xs
      return ((k,v)::xs,rest)
    | _ => none

def item : Reader Setup
  | .word "var" :: .word x :: .eq :: .lc :: ts => do
    let (xs,.semi::more) ← entries 24 ts | none
    return (.record x xs,more)
  | .word "var" :: .word x :: .eq :: .word "false" :: .semi :: ts => some (.marker x,ts)
  | .word "var" :: .word x :: .eq :: .word "function" :: .lp :: .rp ::
      .lc :: .rc :: .semi :: ts => some (.closure x,ts)
  | .word "var" :: .word x :: .eq :: .word "new" :: .word c :: .lp :: .rp ::
      .semi :: ts => some (.construct x c,ts)
  | .word x :: .dot :: .word "prototype" :: .eq :: .word y :: .semi :: ts =>
    some (.inherit x y,ts)
  | .word x :: .dot :: .word k :: .eq :: ts => do
    guard (k == "toString" || k == "valueOf")
    let (b,.semi::more) ← body ts | none
    return (.write x (Assignments.ascii k) b,more)
  | _ => none

def preamble : Nat → Reader (List Setup)
  | 0,_ => none
  | n+1,ts => do
    let some (s,xs) := item ts | return ([],ts)
    let (rest,tail) ← preamble n xs
    return (s::rest,tail)

end JsProof.Test262.KeyOperand
