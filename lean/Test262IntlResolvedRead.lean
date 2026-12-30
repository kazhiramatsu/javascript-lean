import Test262IntlResolvedSyntax
import Test262IntlDisplaySyntax

/-!
Each syntax route preserves object construction, iteration bindings
and the distinction between a fresh method call per probe and repeated
probes on a single result object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects


namespace Read
open PromiseMethod (take)
open IntlDisplay.Read (loop close declare)

def combination (decl : String) (name : Option String) (ts : Tokens) :
    Option (Case × Tokens) := do
  let t ← take ([.word decl] ++ expression) ts
  let t ← match name with
    | none => some t
    | some k => take [.word k,.comma] t
  checked decl (.combo name) (← take [.word "type"] t)

def grouped (ts : Tokens) : Option Program := do
  let ⟨.word decl,_⟩::⟨.word label,_⟩::_ := ts | none
  let (inner,t) ← match label with
    | "styles" | "fallbacks" => do
      guard (decl = "const")
      let (vs,t) ← declare decl label ts
      pure (some (if label = "styles" then "style" else "fallback",vs),t)
    | "types" => do
      guard (decl = "var")
      pure (none,ts)
    | _ => none
  let (types,t) ← declare decl "types" t
  let t ← loop "type" t
  let body ← match inner with
    | none => some t
    | some (name,_) => loop name t
  let (test,t) ← combination decl (inner.map Prod.fst) body
  let t ← close t
  let rest ← if inner.isSome then close t else pure t
  guard rest.isEmpty
  return .grouped types (inner.map Prod.snd) test

def kind (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str value,_⟩::t ← take (expression ++ [.word "type",.colon]) ts | none
  return (value,t)

def defaultFields (ts : Tokens) : Option Program := do
  let (ty,t) ← kind (← take [.word "var"] ts)
  let (test,[]) ← checked "var" (.explicit ty none) t | none
  return .order [test]

def displayed (ts : Tokens) : Option (Case × Tokens) := do
  let (ty,t) ← kind ts
  let ⟨.str lang,_⟩::t ← take [.comma,.word "languageDisplay",.colon] t | none
  let fields := Source.explicit ty (some lang)
  let (test,t) ← probe fields true (← take [.rc,.rp,.semi] t)
  return (⟨fields,[test]⟩,t)

def separate (ts : Tokens) : Option Program := do
  let (one,t) ← displayed (← take [.word "var",.word "dn",.semi] ts)
  let (two,[]) ← displayed t | none
  return .order [one,two]
end Read

def parse (ts : Tokens) := Read.defaultFields ts <|> Read.separate ts <|> Read.grouped ts

end JsProof.Test262.IntlResolved
