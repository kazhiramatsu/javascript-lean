import Test262TemporalInfinityRun

/-!
Keep the exact interpolation text. Only the complete expected
templates are accepted by the parser. The tokens for ellipsis and
template contents cannot be spelled as identifiers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (Reader word take arrow family string)

def template (rev : List Char) : List Char → Option (String × List Char)
  | [] => none
  | '`'::t => some (String.ofList rev.reverse,t)
  | c::t => do
    guard (c.toNat >= 32 && c.toNat < 127 && c != '\\')
    template (c::rev) t

def mark (s : String) := "#template " ++ s

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'.'::'.'::'.'::t => do
    return ⟨.js (.word "#spread"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'`'::cs => do
    let (s,t) ← template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal numeric field token"

namespace Parser

def each (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "forEach",.lp,.lp,.word name,.rp] ts
  take [.lc] (← arrow t)

def done (ts : Tokens) := take [.rc,.rp,.semi] ts

def names : Nat → Reader (List Part)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (s,t) ← TemporalLex.name ts
    let k ← TemporalTypes.part s
    if let some t := take [.rb] t then return ([k],← each "prop" t)
    let (ks,t) ← names n (← take [.comma] t)
    return (k::ks,t)

def binder (id : String) (ts : Tokens) : Option (Fixture × Tokens) := do
  let t ← take [.word "const",.word id,.eq] ts
  let (x,t) ← TemporalConstruct.construct t
  return (⟨id,x⟩,← take [.semi] t)

def binding (ts : Tokens) : Option (Option Fixture × Tokens) := do
  if let some (x,t) := binder "instance" ts then return (some x,t)
  if let some (x,t) := binder "other" ts then return (some x,t)
  return (none,ts)

def base (ts : Tokens) : Option (Option Bag × Tokens) := do
  if let some t := take [.word "const",.word "base",.eq] ts then
    let (xs,t) ← TemporalTypes.Read.literal t
    return (some xs,← take [.semi] t)
  return (none,ts)
end Parser

end JsProof.Test262.TemporalInfinity
