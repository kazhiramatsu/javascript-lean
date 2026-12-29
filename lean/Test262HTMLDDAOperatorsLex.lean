import Test262HTMLDDAOperatorsRun
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! Recognize contiguous logical and comparison operators before
discarding trivia. Each operand form is read completely. There are
no implicit conversions of an unknown reference to undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAOperators
open JsProof.Test262.Runtime (Tokens Lexeme)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open Objects.HTMLDDA (Gate)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '!', '='::'='::t => some (.symbol (.word "!=="),t)
  | '!', '='::t => some (.symbol (.word "!="),t)
  | '=', '='::'='::t => some (.symbol .same,t)
  | '=', '='::t => some (.symbol (.word "=="),t)
  | '&', '&'::'='::t => some (.symbol (.word "&&="),t)
  | '|', '|'::'='::t => some (.symbol (.word "||="),t)
  | '?', '?'::'='::t => some (.symbol (.word "??="),t)
  | '|', '|'::t => some (.symbol (.word "||"),t)
  | '?', '?'::t => some (.symbol (.word "??"),t)
  | '?', t => some (.symbol (.word "?"),t)
  | c,t => Runtime.Lex.read false line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,t) ← piece line c cs
    return part.emit line (← scan n part.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported HTMLDDA token"
  return ts

def permitted (x : String) := BoundInvocation.identifier x &&
  !["Object","assert","Test262Error","$262","undefined","NaN","Infinity"].contains x

def atom : Reader Atom
  | .word "$262" :: .dot :: .word "IsHTMLDDA" :: t => some (.brand,t)
  | .word "NaN" :: t => some (.literal (.number .nan),t)
  | .minus :: .number n :: t => some (.literal (.number (Values.Number.ofNat n).negate),t)
  | t => do
    if let some (v,t) := BoundInvocation.scalar t then return (.literal v,t)
    let .word x :: rest := t | none
    guard (permitted x)
    return (.name x,rest)

def operand (t : Input) : Option (Operand × Input) := do
  let (op,rest) : Unary × Input := match t with
    | .word "typeof" :: rest => (.typeName,rest)
    | .bang :: .bang :: rest => (.doubleNot,rest)
    | .bang :: rest => (.not,rest)
    | _ => (.plain,t)
  let (x,t) ← atom rest
  return (⟨op,x⟩,t)

def equality : Lexeme → Option (Equality × Bool)
  | .same => some (.strict,false)
  | .word "!==" => some (.strict,true)
  | .word "==" => some (.loose,false)
  | .word "!=" => some (.loose,true)
  | _ => none

def gate : Lexeme → Option (Gate × Bool)
  | .both => some (.andThen,false)
  | .word "||" => some (.orElse,false)
  | .word "??" => some (.coalesce,false)
  | .word "&&=" => some (.andThen,true)
  | .word "||=" => some (.orElse,true)
  | .word "??=" => some (.coalesce,true)
  | _ => none

def lhs (assign : Bool) (a : Operand) : Option Lhs :=
  if assign then
    match a with
    | ⟨.plain,.name x⟩ => some (.reference x)
    | _ => none
  else some (.value a)

def arms : Nat → Reader Arms
  | n+1,.word "case" :: t => do
    let (x,.colon :: .word "return" :: t) ← atom t | none
    let (y,.semi :: t) ← atom t | none
    let (rest,t) ← arms n t
    return ((x,y)::rest,t)
  | _,t => some ([],t)

def iife (ts : Input) : Option (Expression × Input) := do
  let t ← consume [.lp,.word "function",.lp,.rp,.lc,.word "switch",.lp] ts
  let (x,.rp :: .lc :: t) ← atom t | none
  let (cs,t) ← arms 10 t
  return (.plain (.switchOn x cs),← consume [.rc,.rc,.rp,.lp,.rp] t)

def expression : Reader Expression
  | .word "Object" :: .dot :: .word "is" :: .lp :: t => do
    let (x,.comma :: t) ← atom t | none
    let (y,.rp :: t) ← atom t | none
    return (.plain (.same x y),t)
  | .lp :: t => iife (.lp::t)
  | ts => do
    let (x,t) ← operand ts
    let op :: tail := t | none
    if op = .word "?" then
      let (a,.colon :: more) ← atom tail | none
      let (b,rest) ← atom more
      return (.plain (.conditional x a b),rest)
    if let some (e,neg) := equality op then
      let (y,rest) ← operand tail
      return (.plain (.equal e neg x y),rest)
    if let some (g,assign) := gate op then
      let l ← lhs assign x
      let (y,rest) ← atom tail
      return (.lazy g l y,rest)
    return (.plain (.single x),t)

end JsProof.Test262.HTMLDDAOperators
