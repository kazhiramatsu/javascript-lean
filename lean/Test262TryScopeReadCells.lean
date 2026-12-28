import Test262TryScopeRun
import Test262AsyncFromSyncSyntax

/-!
Consume hoisted var declarations, lexical x initialization, assignments and probe expressions. Only x may be read from a closure. All destinations use separate reserved slots. Redeclaring a lexical x as var, shadowing the same parameter and reading an uninitialized slot are excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken)
open ParameterScope.Read (literal)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lex := AsyncFromSync.lexAll

def probeName : Reader String
  | ⟨.word name,_⟩::ts => do
    guard (["probe","probeBefore","probeInside","probeTry","probeParam","probeBlock"].contains name)
    pure (name,ts)
  | _ => none

def closure (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "function",.lp,.rp,.lc,.word "return"] ts)
  take [.word "x",.semi,.rc] ts

structure Header where
  lexical : Option Bool := none
  destinations : List String := []
  before : List Effect := []

def readVar (decl : Header) : Reader Header := fun ts => do
  if let some ts := take [.word "x"] ts then
    guard decl.lexical.isNone
    let decl := {decl with lexical := some false}
    if let some tail := take [.eq] ts then
      let (v,tail) ← literal tail
      pure ({decl with before := decl.before ++ [.assign v]},tail)
    else pure (decl,ts)
  else
    let (probe,ts) ← probeName ts
    guard (!decl.destinations.contains probe)
    let decl := {decl with destinations := probe :: decl.destinations}
    if let some tail := take [.eq] ts then
      pure ({decl with before := decl.before ++ [.capture probe]},← closure tail)
    else pure (decl,ts)

def varList : Nat → Header → Reader Header
  | 0,_ => fun _ => none
  | n+1,decl => fun ts => do
    let (decl,ts) ← readVar decl ts
    if let some tail := take [.comma] ts then varList n decl tail
    else pure (decl,← take [.semi] ts)

def headers : Nat → Header → Reader Header
  | 0,_ => fun _ => none
  | n+1,h => fun ts => do
    if let some tail := take [.word "var"] ts then
      let (h,ts) ← varList 8 h tail
      headers n h ts
    else if let some tail := take [.word "let",.word "x",.eq] ts then
      guard h.lexical.isNone
      let (v,ts) ← literal tail
      headers n {h with lexical := some true,before := h.before ++ [.initX v]} (← take [.semi] ts)
    else pure (h,ts)

inductive Place where
  | attempt | handler | outside
  deriving DecidableEq

structure Block where
  instructions : List Effect := []
  lexical : Bool := false
  redeclared : Bool := false

def Block.push (b : Block) (a : Effect) :=
  {b with instructions := b.instructions ++ [a]}

def instructions (site : Place) : Nat → Block → Reader Block
  | 0,_ => fun _ => none
  | n+1,b => fun ts => do
    if let some tail := take [.word "var",.word "x",.eq] ts then
      guard (site ≠ .outside)
      guard (!b.lexical)
      let (v,tail) ← literal tail
      instructions site n {(b.push (.assign v)) with redeclared := true} (← take [.semi] tail)
    else if let some tail := take [.word "let",.word "x",.eq] ts then
      guard (site = .handler)
      guard (!b.lexical && !b.redeclared)
      let (v,tail) ← literal tail
      instructions site n {(b.push (.initX v)) with lexical := true} (← take [.semi] tail)
    else if let some tail := take [.word "x",.eq] ts then
      let (v,tail) ← literal tail
      instructions site n (b.push (.assign v)) (← take [.semi] tail)
    else if let some (name,tail) := probeName ts then
      let tail ← closure (← take [.eq] tail)
      instructions site n (b.push (.capture name)) (← take [.semi] tail)
    else pure (b,ts)

def payload : Reader Payload := fun ts => do
  let ts ← tight (← take [.word "throw"] ts)
  if let some tail := take [.lb,.rb] ts then pure (.items [],tail)
  else if let some tail := take [.lb] ts then
    let (v,tail) ← literal tail
    pure (.items [v],← take [.rb] tail)
  else
    let (v,ts) ← literal ts
    pure (.scalar v,ts)

end JsProof.Test262.TryScope
