import Test262FunctionNameAssignmentFragments

/-! All three for-of loops traverse the same table, using fresh iterators.
The prelude allocates three distinct symbols. None is a computed assignment key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

open FunctionNameFor (routine outside table)

structure Assignment where
  base : Script
  paren : Script
  plainRight : Script
  arrowRight : Script
  properties : Script
  reused : Script
  deriving Repr, Lean.ToExpr

structure Program where
  entries : List Sample
  steps : Assignment
  variables : Script
  lexicals : Script
  deriving Repr, Lean.ToExpr

structure Layout where
  entries : List Sample
  a : Text
  b : Text
  c : Text
  d : Text
  e : Text
  f : Text
  v : Text
  l : Text
  deriving Lean.ToExpr

def statements (ts : Tokens) : Option (List Text × Tokens) := do
  let k := "testAssignmentExpression"
  let (a,t) ← direct (← routine k ts)
  let (b,t) ← direct t
  let t ← take [.word "if",.lp,.bang,.word "expr",.dot,.word "includes",.lp,
    .str [61,62],.rp,.rp,.lc] t
  let (c,t) ← direct t
  let (d,t) ← direct (← take [.rc,.word "else",.lc] t)
  let (e,t) ← direct (← take [.rc] t)
  let (f,t) ← direct t
  return ([a,b,c,d,e,f],← outside k t)

def symbol (name : String) (args : List Lexeme) :=
  take ([.word "var",.word name,.eq,.word "Symbol",.lp] ++ args ++ [.rp,.semi])

def layout (ts : Tokens) : Option Layout := do
  let t ← symbol "fooSymbol" [.str (FunctionMetadata.ascii "foo")] ts
  let t ← symbol "emptySymbol" [.str []] t
  let t ← symbol "undefSymbol" [] t
  let (rows,t) ← table (← take [.word "var",.word "globalVar",.semi] t)
  let (steps,t) ← statements t
  let k := "testVariableDeclaration"
  let (variables,t) ← direct (← routine k t)
  let t ← outside k t
  let q := "testLexicalBinding"
  let (lexicals,t) ← direct (← routine q t)
  let [] ← outside q t | none
  let [a,b,c,d,e,f] := steps | none
  return ⟨rows,a,b,c,d,e,f,variables,lexicals⟩


def fragment (reader : Tokens → Option Script) (raw : Text) : Option Script := do
  reader (← template raw)

/-- Reduction checkpoints for longer assignment expressions. No change
to the lexical grammar, and no segment may start or end mid-string. -/
structure Scan where
  chunks : Pieces
  left : Tokens
  right : Tokens
  deriving Lean.ToExpr

def propose (t : Text) : Option Scan := do
  let p ← parts t
  return ⟨p,← front p,← back p⟩

theorem staged {s : Text} {q : Scan} {r}
    (size : decide (s.length ≤ 2048) = true)
    (found : parts s = some q.chunks)
    (safe : separated q.chunks.head q.chunks.more = true)
    (a : front q.chunks = some q.left)
    (b : back q.chunks = some q.right)
    (done : basic (q.left ++ q.right) = some r) :
    fragment basic s = some r := by
  refine Assign.bind_some_iff.mpr ⟨_,?_,done⟩
  refine Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · unfold guard
    split
    · rfl
    next bad => exact False.elim (bad (of_decide_eq_true size))
  refine Assign.bind_some_iff.mpr ⟨_,found,?_⟩
  unfold scanParts
  rw [safe]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
  exact Assign.bind_some_iff.mpr ⟨_,a,Assign.bind_some_iff.mpr ⟨_,b,rfl⟩⟩

def decode (s : Layout) : Option Program := do
  let a ← fragment basic s.a
  let b ← fragment grouped s.b
  let c ← fragment (conjunction false) s.c
  let d ← fragment (conjunction true) s.d
  let e ← fragment members s.e
  let f ← fragment copies s.f
  let v ← fragment variableDecl s.v
  let l ← fragment lexicalDecl s.l
  return ⟨s.entries,⟨a,b,c,d,e,f⟩,v,l⟩

def parse (ts : Tokens) : Option Program := do decode (← layout ts)

theorem assembled {ts : Tokens} {s : Layout} {p : Program}
    (outer : layout ts = some s)
    (table : s.entries = p.entries)
    (a0 : fragment basic s.a = some p.steps.base)
    (b0 : fragment grouped s.b = some p.steps.paren)
    (c0 : fragment (conjunction false) s.c = some p.steps.plainRight)
    (d0 : fragment (conjunction true) s.d = some p.steps.arrowRight)
    (e0 : fragment members s.e = some p.steps.properties)
    (f0 : fragment copies s.f = some p.steps.reused)
    (v0 : fragment variableDecl s.v = some p.variables)
    (l0 : fragment lexicalDecl s.l = some p.lexicals) :
    parse ts = some p := by
  unfold parse
  rw [outer]
  change decode s = some p
  unfold decode
  refine Assign.bind_some_iff.mpr ⟨_,a0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,b0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,c0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,d0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,e0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,f0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,v0,?_⟩
  refine Assign.bind_some_iff.mpr ⟨_,l0,?_⟩
  rw [table]
  rfl

def Symbols :=
  let a := FunctionNameFor.initial.symbol (some (FunctionMetadata.ascii "foo"))
  let b := a.2.symbol (some [])
  let c := b.2.symbol none
  a.1 = .symbol 0 ∧ b.1 = .symbol 1 ∧ c.1 = .symbol 2

theorem fresh : Symbols := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.FunctionNameAssignment
