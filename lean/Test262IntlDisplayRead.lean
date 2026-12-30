import Test262IntlDisplaySyntax

/-!
Both sides of instanceof and the prototype comparison are bound to
the service actually constructed in the loop. The type binding is
either a shorthand, a nested forEach binding, or the literal language.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplay
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Objects.Intl (Service)
namespace Read
open IntlConstruction.Read (ascii service)
open PromiseMethod (take)

def bag (s : Service) (name : String) (outer : Bool) : Option (List Lexeme) := do
  if s = .segmenter then
    guard (!outer && decide (name = "localeMatcher"))
    return [.word "undefined",.comma,.lc,.word name,.rc]
  guard (s = .display)
  let base : List Lexeme := [.str (ascii "en"),.comma,.lc,.word name]
  if outer then
    guard (name = "style")
    return base ++ [.comma,.word "type",.rc]
  if name = "type" then return base ++ [.rc]
  return base ++ [.comma,.word "type",.colon,.str (ascii "language"),.rc]

def check (name : String) (s : Service) (ts : Tokens) : Option Tokens := do
  let key := s.name
  let message : List Lexeme := [.comma,.word "#template",.word name,.rp,.semi]
  let t ← take ([.word "assert",.lp,.word "obj",.word "instanceof",.word "Intl",.dot,
    .word key] ++ message) ts
  take (IntlConstruction.Read.assertion ++ [.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "obj",.rp,.comma,.word "Intl",.dot,.word key,.dot,.word "prototype"] ++ message) t

def nested (ts : Tokens) : Option (Option (List Objects.Value) × Tokens) := do
  if let ⟨.word "const",_⟩::_ := ts then
    let (values,t) ← declare "const" "types" ts
    return (some values,← loop "type" t)
  return (none,ts)

end Read
open Read
open PromiseMethod (take)

def parse (ts : Tokens) : Option Program := do
  let _::⟨.word label,_⟩::_ := ts | none
  let name ← field label
  let (xs,t) ← declare "const" label ts
  let (types,t) ← nested t
  let t ← loop name t
  let kind := if types.isSome then "var" else "const"
  let (s,t) ← IntlConstruction.Read.service
    (← take [.word kind,.word "obj",.eq,.word "new"] t)
  let params ← bag s name types.isSome
  let t ← check name s (← take ([.lp] ++ params ++ [.rp,.semi]) t)
  let t ← close t
  let rest ← if types.isSome then close t else pure t
  guard (rest.isEmpty)
  return ⟨s,name,xs,types⟩

end JsProof.Test262.IntlDisplay
