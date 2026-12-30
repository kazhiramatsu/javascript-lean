import Test262IntlDurationPatternLex

/-!
Parse all record fields and the declaration of an optional named style. Reject signed zero, repeated fields and computed keys in this branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPattern
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Duration.Styles (Form styles ordered)
open Intl.Options (ascii)
open PromiseMethod (take Reader)
namespace Read

def integer : Reader Int
  | ⟨.number n,_⟩::t => some (↑n,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => if n > 0 then some (-↑n,t) else none
  | _ => none

def fields : Nat → Reader Fields
  | _,⟨.rc,_⟩::t => some ([],t)
  | fuel+1,⟨.word name,_⟩::⟨.colon,_⟩::t => do
    let k ← ordered.find? (fun k => k.name == name)
    let (x,t) ← integer t
    match t with
    | ⟨.rc,_⟩::xs => return ([(k,x)],xs)
    | ⟨.comma,_⟩::xs =>
      let (tail,t) ← fields fuel xs
      guard (!tail.any (fun v => v.1 == k))
      return ((k,x)::tail,t)
    | _ => none
  | _,_ => none

def duration (ts : Tokens) : Option (Fields × Tokens) := do
  let t ← take [.word "const",.word "duration",.eq,.lc] ts
  let (xs,rest) ← fields 10 t
  guard (!xs.isEmpty)
  return (xs,← take [.semi] rest)

def style : Reader (Option Form)
  | ⟨.word "const",_⟩::⟨.word "style",_⟩::⟨.eq,_⟩::⟨.str s,_⟩::⟨.semi,_⟩::ts => do
    let f ← styles.find? (fun x => decide (ascii x.name = s))
    return (some f,ts)
  | ts => some (none,ts)

def ctor (f : Option Form) (always : Bool) :=
  let st : List Lexeme := if f.isSome then [.word "style"] else []
  let hrs : List Lexeme := if always then [.word "hoursDisplay",.colon,.str (ascii "always")] else []
  let body := st ++ (if f.isSome && always then [.comma] else []) ++ hrs
  if body.isEmpty then [] else [.comma,.lc] ++ body ++ [.rc]

def format (f : Option Form) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "const",.word "df",.eq,.word "new",.word "Intl",.dot,
    .word "DurationFormat",.lp,.str (ascii "en")] ts
  let (a,rest) ← [true,false].findSome? (fun a => do return (a,← take (ctor f a) t))
  return (a,← take [.rp,.semi] rest)

def setup (after : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let (xs,f,rest) ←
    if after then do
      let (xs,t) ← duration ts
      let (f,t) ← style t
      pure (xs,f,t)
    else do
      let (f,t) ← style ts
      let (xs,t) ← duration t
      pure (xs,f,t)
  let (always,t) ← format f rest
  return (⟨f,always,xs⟩,t)

def expected (parts : Bool) :=
  let name := if parts then "partitionDurationFormatPattern" else "formatDurationFormatPattern"
  [Lexeme.word "const",.word "expected",.eq,.word name,.lp,.word "df",.comma,
    .word "duration",.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.setup false ts
  let t ← take (Read.expected false) t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "df",.dot,.word "format",
    .lp,.word "duration",.rp,.comma,.word "expected",.comma,
    .word (if p.style.isSome then "#style" else "#basic"),.rp,.semi] t | none
  return p

end JsProof.Test262.IntlDurationPattern
