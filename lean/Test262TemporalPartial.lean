import Test262TemporalPartialRead

/-!
Fallible partial updates in closed Scripts. The loop form fixes
the binding in the arrow and the diagnostic substitution together.
Disallow shadowing the receiver, assertion, constructors or any
builtin used by a default initializer.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartial
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take word arrow)

def head : Style → List Runtime.Lexeme
  | .destructure => [.lb,.word "value",.comma,.word "message",.eq,.word "String",.lp,
      .word "value",.rp,.rb]
  | .typeofLabel => [.word "argument"]
  | .stringLabel => [.word "s"]
  | .forEach => []

def message : Style → List Runtime.Lexeme
  | .destructure => [.word "value",.rp,.comma,.word "message"]
  | .typeofLabel => [.word "argument",.rp,.comma,.word (TemporalInvalid.tag 1)]
  | .stringLabel => [.word "s",.rp,.comma,.word "s"]
  | .forEach => [.word "bad",.rp,.comma,.word (TemporalInvalid.tag 2)]

def loop (name source : String) (style : Style) (ts : Tokens) : Option Tokens := do
  let t ← if style = .forEach then do
      let t ← take [.word source,.dot,.word "forEach",.lp,.lp,.word "bad",.rp] ts
      take [.lc] (← arrow t)
    else take ([.word "for",.lp,.word "const"] ++ head style ++
      [.word "of",.word source,.rp,.lc]) ts
  let t ← take (message style ++ [.rp,.semi,.rc]) (← assertion name t)
  if style = .forEach then take [.rp,.semi] t else return t

def table (name : String) (ts : Tokens) : Option Table := do
  let (source,t) ← word (← take [.word "const"] ts)
  let s ← match source with
    | "tests" => some Style.destructure
    | "args" => some .typeofLabel
    | "strings" => some .stringLabel
    | "baddies" => some .forEach
    | _ => none
  let (rs,t) ← readRows name s 34 (← take [.eq,.lb] t)
  let [] ← loop name source s t | none
  return ⟨source,s,rs⟩

def parse (ts : Tokens) : Option Program := do
  let ((false,f,d),t) ← TemporalRelations.Parser.definition ts | none
  guard (!["Symbol","String","TypeError","message","value","s","bad","argument"].contains d.name)
  let (ds,t) ← directArgs d.name 18 t
  if t.isEmpty then return ⟨f,d,ds,none⟩
  return ⟨f,d,ds,some (← table d.name t)⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ t, Executed strict (Initial.realm p.family) Initial.err p {} Initial.world t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,realized ok proof⟩

end JsProof.Test262.TemporalPartial
