import Test262GeneratorMetaLex

/-!
ECMA-262 §20.2.1.1.1 CreateDynamicFunction, generator kind.
Inputs already are Strings. Join parameter fragments with literal
commas and parse them separately from the body. The accepted tokens
exclude comments and delimiter tricks across the two parse goals.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

namespace Dynamic

def partition : List Text → Text × Text
  | [] => ([],[])
  | [body] => ([],body)
  | [p,body] => (p,body)
  | p::q::r::rest =>
    let tail := partition (q::r::rest)
    (p ++ 44::tail.1,tail.2)

def strings : List Datum → Option (List Text)
  | [] => some []
  | .text x::xs => do return x::(← strings xs)
  | _ => none

def tokenize (s : Text) : Option Tokens := do
  guard (s.all fun c => c < 128 && c != 47)
  scan (s.length+1) false (s.map Char.ofNat)

def parameters : Nat → Tokens → Option (List String)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,ts) ← Read.name ts
    if ts.isEmpty then return [x]
    let xs ← parameters n (← Read.take [.comma] ts)
    guard (!xs.contains x)
    return x::xs

def body : Tokens → Option Body
  | [] => some .empty
  | ⟨.word "yield",_⟩::⟨.number n,false⟩::ts => do
    let [] ← Read.finish ts | none
    return .yieldNumber n
  | ⟨.word "yield",_⟩::t::ts => do
    guard (!t.line)
    let (x,ts) ← Read.name (t::ts)
    let (y,ts) ← Read.name (← Read.take [.plus] ts)
    let [] ← Read.finish ts | none
    return .yieldSum x y
  | ts => do
    let (x,ts) ← Read.name ts
    let [] ← Read.finish ts | none
    return .discard x

def compile (args : List Datum) : Option Code := do
  let texts ← strings args
  let (p,b) := partition texts
  let names ← parameters 16 (← tokenize p)
  let code ← body (← tokenize b)
  return ⟨names,code⟩

theorem separate {args code} (ok : compile args = some code) :
    ∃ texts pt bt, strings args = some texts ∧
      tokenize (partition texts).1 = some pt ∧
      tokenize (partition texts).2 = some bt ∧
      parameters 16 pt = some code.parameters ∧ body bt = some code.body := by
  rw [compile] at ok
  obtain ⟨texts,inputs,ok⟩ := unpack ok
  obtain ⟨pt,tokP,ok⟩ := unpack ok
  obtain ⟨names,readP,ok⟩ := unpack ok
  obtain ⟨bt,tokB,ok⟩ := unpack ok
  obtain ⟨parsed,readB,ok⟩ := unpack ok
  cases ok
  exact ⟨texts,pt,bt,inputs,tokP,tokB,readP,readB⟩

theorem no_parameters (s : Text) :
    partition [s] = ([],s) := rfl

theorem parameter_comma (p q rest : Text) :
    partition [p,q,rest] = (p ++ 44::q,rest) := rfl

end Dynamic
end JsProof.Test262.GeneratorMeta
