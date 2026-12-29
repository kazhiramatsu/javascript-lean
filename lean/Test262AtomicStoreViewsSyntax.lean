import Test262AtomicStoreViewsRun

/-!
The only new punctuation is <, || and ==. These three tokens have spellings impossible for identifiers. A line break after return or before postfix ++ is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

open AsyncFromSync (take textToken)
open AtomicViews (fixture same sample message indexed finish endLoop)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '<','='::_ | '<','<'::_ | '|','|'::'='::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | '|','|'::tail => some (.symbol (.word "||"),tail)
  | '=','='::'='::_ => none
  | '=','='::tail => some (.symbol (.word "=="),tail)
  | _,_ => AtomicViews.part line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported atomic store token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def adjacent : Tokens → Option Tokens
  | a::xs => if a.line then none else some (a::xs)
  | _ => none

def returning (ts : Tokens) := do adjacent (← take [.word "return"] ts)

def item : Read Expr := fun t => do
  match t with
  | ⟨.word "undefined",_⟩::rest => pure (.missing,rest)
  | ⟨.word "Math",_⟩::rest => pure (.pi,← take [.dot,.word "PI"] rest)
  | ⟨.word "BigInt",_⟩::rest =>
    let (s,t) ← textToken (← take [.lp] rest)
    pure (.fromText s,← take [.rp] t)
  | ⟨.lc,_⟩::rest =>
    let t ← take [.word "valueOf",.colon,.word "function",.lp,.rp,.lc] rest
    let (x,t) ← AtomicViews.scalar (← returning t)
    pure (.object x,← take [.semi,.rc,.rc] t)
  | ⟨.str s,_⟩::rest => pure (.text s,rest)
  | _ =>
    let (x,t) ← AtomicViews.scalar t
    pure (.literal x,t)

def array : Nat → Read (List Expr)
  | 0,_ => none
  | fuel+1,t => do
    let (x,t) ← item t
    match t with
    | ⟨.rb,_⟩::rest => pure ([x],rest)
    | ⟨.comma,_⟩::rest =>
      let (xs,t) ← array fuel rest
      pure (x::xs,t)
    | _ => none

def loopStart (ts : Tokens) := do
  let t ← take [.semi,.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi] ts
  let t ← take [.word "i",.word "<",.word "values",.dot,.word "length",.semi,.word "i"] t
  let t ← take [.increment,.rp,.lc,.word "let",.word "val",.eq] (← adjacent t)
  take [.word "values",.lb,.word "i",.rb,.semi] t

def body (big : Bool) : Read Body := fun ts => do
  let t ← take [.word "Atomics",.dot,.word "store",.lp,.word "view"] (← same ts)
  let t ← take [.comma,.number 3,.comma,.word "val",.rp,.comma] t
  let name := if big then "BigInt" else "ToInteger"
  let (a,t) ← message (← take [.word name,.lp,.word "val",.rp] t)
  let t ← take [.eq,.word "val",.semi] (← sample t)
  let (3,t) ← indexed (← same t) | none
  let (b,t) ← message (← sample (← take [.comma] t))
  pure (⟨big,a,b⟩,← take [.rc] t)

end JsProof.Test262.AtomicStoreViews
