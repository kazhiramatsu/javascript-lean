import Test262IteratorAdaptProgram

/-! Keep strict identity inequality as its own token. A separated
bang followed by equality must not become !==. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorAdapt
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '!', '=' :: '=' :: cs => some (.symbol (.word "!=="),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,rest) ← piece line c cs
    let tail ← scan n p.after rest
    return p.emit line tail

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported Iterator.from token"
  return ts

def arg (ts : Input) : Option (IteratorInputs.Atom × Input) := do
  let (a,tail) ← IteratorInputs.atom {} ts
  match a with
  | .plain | .scalar _ | .symbol _ => return (a,tail)
  | _ => none

def invalid (ts : Input) : Option (Bad × Input) := do
  let start ← consume [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.word "Iterator",.dot,.word "from",.lp] ts
  if let some tail := consume [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.colon] start then
    let (a,.rc :: .rp :: rest) ← arg tail | none
    return (⟨true,a⟩,← finish rest)
  let (a,.rp :: rest) ← arg start | none
  return (⟨false,a⟩,← finish rest)

def invalidList : Nat → Input → Option (List Bad)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← invalid ts
    return x :: (← invalidList fuel t)

def declaration (ts : Input) : Option ((ClassSpec × String) × Input) := do
  let .word "class" :: .word cls :: rest := ts | none
  let (base,t) := match rest with
    | .word "extends" :: .word "Iterator" :: tail => (true,tail)
    | _ => (false,rest)
  let .lc :: t := t | none
  let (symbol,t) := match consume [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
      .word "return",.word "this",.semi,.rc] t with
    | some tail => (true,tail)
    | none => (false,t)
  let t ← consume [.word "next",.lp,.rp,.lc,.word "return",.lc,.word "done",.colon,
    .word "false",.comma,.word "value",.colon] t
  let (counter,t) ← match t with
    | .number 0 :: tail => do
      let tail ← consume [.rc,.semi,.rc,.rc] tail
      some (false,tail)
    | _ => do
      let tail ← consume [.word "this",.dot,.word "value",.increment,.rc,.semi,.rc,
        .word "value",.eq,.number 0,.semi,.rc] t
      some (true,tail)
  return ((⟨base,symbol,counter⟩,cls),t)

end JsProof.Test262.IteratorAdapt
