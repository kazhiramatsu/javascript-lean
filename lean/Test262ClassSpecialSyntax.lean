import Test262ClassGrammar

/-!
Special names of uninvoked async methods. The ordinary non-static
constructor is a distinct grammar production from any static method
named constructor. The three forms have different public and private
destinations. A newline after async is deliberately unsupported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSpecial
open Values Objects
open Classes
abbrev World := Classes.Store
abbrev Tokens := Classes.Tokens
abbrev lexAll := Classes.lexAll

inductive Site where
  | proto | staticCtor | privatePrototype
  deriving Repr, Lean.ToExpr

structure Definition where
  expression : Bool
  generator : Bool
  site : Site
  deriving Repr, Lean.ToExpr

structure Program where
  definition : Definition
  assertions : List Grammar.Assertion
  deriving Repr, Lean.ToExpr

def Definition.entry (d : Definition) : Grammar.Entry :=
  let form := if d.generator then Grammar.Form.generator none else .ordinary none
  match d.site with
  | .proto => ⟨"prototype",false,false,form⟩
  | .staticCtor => ⟨"constructor",false,true,form⟩
  | .privatePrototype => ⟨"prototype",true,true,form⟩

def Definition.decl (d : Definition) : Grammar.Declaration :=
  let rest := match d.site with
    | .staticCtor => [Grammar.Entry.mk "constructor" false false (.ordinary none)]
    | _ => []
  ⟨"C",d.expression,d.entry :: rest⟩

def Program.base (p : Program) : Grammar.Program := ⟨[p.definition.decl],p.assertions⟩

namespace Read
open Classes (eat Kind)
open Classes.Grammar.Reader (take)

def start (t : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word "class",.word "C",.lc] t then return (false,t)
  return (true,← take [.word "var",.word "C",.assign,.word "class",.lc] t)

def shape (stat : Bool) (t : Tokens) : Option (Site × Tokens) := do
  let body := [Kind.lp,.rp,.lc,.rc]
  if !stat then return (.proto,← take (.word "prototype"::body) t)
  if let some t := take (.hidden "prototype"::body) t then return (.privatePrototype,t)
  let ctor := Kind.word "constructor" :: body
  return (.staticCtor,← take (ctor ++ ctor) t)

def definition (t : Tokens) : Option (Definition × Tokens) := do
  let (expr,t) ← start t
  let stat := eat (.word "static") t
  let t ← eat (.word "async") (stat.getD t)
  guard (t.head?.any fun token => !token.line)
  let star := eat .times t
  let (pos,t) ← shape stat.isSome (star.getD t)
  let t ← eat .rc t
  let t ← if expr then eat .semi t else some ((eat .semi t).getD t)
  return (⟨expr,star.isSome,pos⟩,t)
end Read

def parse (t : Tokens) : Option Program := do
  let (definition,t) ← Read.definition t
  return ⟨definition,← Grammar.Reader.assertions 24 t⟩

theorem valid_declaration (d : Definition) : d.decl.valid = true := by
  obtain ⟨expr,gen,pos⟩ := d
  cases gen <;> cases pos <;> rfl
end JsProof.Test262.ClassSpecial
