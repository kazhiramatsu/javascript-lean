import Test262IteratorInvalidInnerLoop

/-! A decimal 0n array element is indivisible. The current reader uses
an explicit terminator and never joins a separated n to a Number. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInvalidInner
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def symbolPart (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '0','n'::c::rest => do
    guard ([',',']',' ','\t','\r','\n'].contains c)
    return (.symbol (.word "0n"),c::rest)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Tokens → Option Tokens
  | _,_,[],rev => some rev.reverse
  | 0,_,_::_,_ => none
  | fuel+1,line,c::cs,rev => do
    let (part,t) ← symbolPart line c cs
    scan fuel part.after t (part.emit line rev)

def lexAll (s : String) : JsProof.Result Tokens := do
  let input := bytes s
  let some ts := scan input.length true input [] | reject "syntax" "unsupported inner element"
  return ts

def readItem (cls : String) : Reader Element
  | .word "new" :: .word x :: .lp :: .rp :: t => do guard (x == cls); return (.custom,t)
  | .word "Symbol" :: .lp :: .str s :: .rp :: t => some (.symbol (some s),t)
  | .word "Symbol" :: .lp :: .rp :: t => some (.symbol none,t)
  | .lc :: .rc :: t => some (.ordinary,t)
  | .word "0n" :: t => some (.primitive (.big 0),t)
  | t => do
    let (d,t) ← BoundInvocation.scalar t
    return (.primitive d,t)

def readArray (cls : String) : Nat → Reader (List Element)
  | _,.rb :: .semi :: t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← readItem cls ts
    match t with
    | .comma :: t =>
      let (xs,rest) ← readArray cls n t
      return (x::xs,rest)
    | .rb :: .semi :: rest => return ([x],rest)
    | _ => none

def invalidClass : Reader String
  | .word "class" :: .word name :: t => do
    let rest ← consume [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,
      .lc,.word "return",.lc,.rc,.semi,.rc,.rc] t
    return (name,rest)
  | _ => none

end JsProof.Test262.IteratorInvalidInner
