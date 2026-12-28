import Test262SwitchScopeCheck
import Test262TryScopeReadCells

/-!
The unique lexical declaration is counted over the whole case block, including skipped clauses. Repeated var declarations may share one slot. All saved functions have real declared destinations. Eval is parsed only in the isolated noStrict profile, including the complete inner Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScope
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken finish)
open ParameterScope.Read (literal)
open Values (Text)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
def lex := AsyncFromSync.lexAll

structure Header where
  mode : Mode
  names : List String

def name : Reader String
  | ⟨.word n,_⟩::ts => do
    guard (["probe1","probe2","probeDefault","probeDefaultBeforeCase","probeCase",
      "probeExpr","probeSelector","probeStmt","probeBefore"].contains n)
    pure (n,ts)
  | _ => none

def destinations : Nat → List String → Reader (List String)
  | 0,_,_ => none
  | k+1,names,ts => do
    let (n,ts) ← name ts
    guard (!names.contains n && n != "probeBefore")
    if let some tail := take [.comma] ts then destinations k (n::names) tail
    else pure (n::names,← take [.semi] ts)

def closure (ts : Tokens) := do TryScope.closure (← take [.eq] ts)

def header (dynamic : Bool) (ts : Tokens) : Option (Header × Tokens) := do
  if dynamic then
    let (names,ts) ← destinations 8 [] (← take [.word "var"] ts)
    let ts ← closure (← take [.word "var",.word "probeBefore"] ts)
    pure (⟨.evaluated,"probeBefore"::names⟩,← take [.semi] ts)
  else if let some rest := take [.word "let",.word "x",.eq] ts then
    let (v,rest) ← literal rest
    let (names,rest) ← destinations 8 [] (← take [.semi,.word "var"] rest)
    pure (⟨.lexical v,names⟩,rest)
  else pure (⟨.bare,[]⟩,ts)

def save (h : Header) (ts : Tokens) : Option (String × Tokens) := do
  let (n,ts) ← name ts
  guard (h.names.contains n && n != "probeBefore")
  pure (n,← closure ts)

def code (dynamic : Bool) (ts : Tokens) : Option (Option Text × Tokens) := do
  if let some tail := take [.word "eval",.lp] ts then
    guard dynamic
    let (src,tail) ← textToken tail
    let ⟨"x",some _⟩ ← ScopeEval.Inner.parse src | none
    pure (some src,← take [.rp,.comma] tail)
  else pure (none,ts)

def expr (h : Header) (ts : Tokens) : Option (Expr × Tokens) := do
  if let some (v,tail) := literal ts then pure (.literal v,tail)
  else
    let (source,ts) ← code h.mode.evalEnabled ts
    let (n,ts) ← save h ts
    if let some tail := take [.comma] ts then
      let (v,tail) ← literal tail
      pure (.save source n (some v),tail)
    else pure (.save source n none,ts)

def statement (h : Header) (ts : Tokens) : Option (Stmt × Tokens) := do
  if let some tail := take [.word "var",.word "f"] ts then
    let .bare := h.mode | none
    pure (.varF,← finish tail)
  else if let some tail := take [.word "let",.word "x",.eq] ts then
    let .lexical _ := h.mode | none
    let (v,tail) ← literal tail
    pure (.letX v,← take [.semi] tail)
  else if let some tail := take [.word "var",.word "x",.eq] ts then
    let .evaluated := h.mode | none
    let (v,tail) ← literal tail
    pure (.varX v,← take [.semi] tail)
  else
    let (n,ts) ← save h ts
    pure (.save n,← take [.semi] ts)

def statements (h : Header) : Nat → Reader (List Stmt)
  | 0,_ => none
  | k+1,ts => do
    if let some (s,t) := statement h ts then
      let (rest,t) ← statements h k t
      pure (s::rest,t)
    else pure ([],ts)

def clauses (h : Header) : Nat → Bool → Reader (List Clause)
  | 0,_,_ => none
  | k+1,hasDefault,ts => do
    if let some tail := take [.rc] ts then pure ([],tail)
    else
      let (test,ts) ← if let some tail := take [.word "default"] ts then do
          guard (!hasDefault)
          pure (none,tail)
        else do
          let (e,tail) ← expr h (← take [.word "case"] ts)
          pure (some e,tail)
      let (body,ts) ← statements h 9 (← take [.colon] ts)
      let (more,ts) ← clauses h k (hasDefault || test.isNone) ts
      pure ((test,body)::more,ts)

def declarations : List Stmt → Nat
  | [] => 0
  | .save _::xs => declarations xs
  | _::xs => declarations xs + 1

def count : List Clause → Nat
  | [] => 0
  | (_,xs)::ys => declarations xs + count ys

def block (h : Header) (ts : Tokens) : Option (Block × Tokens) := do
  let (disc,ts) ← expr h (← take [.word "switch",.lp] ts)
  let (cs,ts) ← clauses h 8 false (← take [.rp,.lc] ts)
  let n := count cs
  match h.mode with
  | .lexical _ => guard (n = 1);pure (⟨true,disc,cs⟩,ts)
  | .evaluated => guard (n > 0);pure (⟨false,disc,cs⟩,ts)
  | .bare => guard (n ≥ 2);pure (⟨false,disc,cs⟩,ts)

end JsProof.Test262.SwitchScope
