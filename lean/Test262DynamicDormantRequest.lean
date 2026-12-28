import Test262DynamicImportRead

/-!
Keep the phase of an unentered ImportCall in the captured source.
Ordinary imports use the existing nested grammar. For each optional
phase we accept a single literal argument, with no options or spread.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicDormant
open DynamicSyntax (Tokens Reader)
open ModuleAsync.Read (take)

inductive Phase where
  | evaluation | source | deferred
  deriving Repr, DecidableEq

inductive Request where
  | evaluation (e : DynamicSyntax.Expr)
  | source (text : Values.Text)
  | deferred (text : Values.Text)
  deriving Repr

def Request.depth : Request → Nat
  | .evaluation e => e.depth
  | .source _ | .deferred _ => 1

def Request.phase : Request → Phase
  | .evaluation _ => .evaluation
  | .source _ => .source
  | .deferred _ => .deferred

def phaseSite (selector : String) : Negative.Imports.Site :=
  ⟨false,[selector],some [.expression],.value,false⟩

def Request.Grammar (strict : Bool) : Request → Prop
  | .evaluation e => ∀ t ∈ e.tails, Negative.Imports.Permitted strict t.site
  | .source _ => Negative.Imports.Permitted strict (phaseSite "source")
  | .deferred _ => Negative.Imports.Permitted strict (phaseSite "defer")

theorem Request.permitted (r : Request) (strict : Bool) : r.Grammar strict := by
  cases r with
  | evaluation e => exact e.permitted strict
  | source _ => exact ⟨rfl,.source,.one .ordinary,.value⟩
  | deferred _ => exact ⟨rfl,.defer,.one .ordinary,.value⟩

def literal (selector : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ⟨.str spec,_⟩ :: tail ← take [.word "import",.dot,.word selector,.lp] ts | none
  return (spec,← take [.rp] tail)

def request : Phase → Reader Request
  | .evaluation => fun ts => do
    let (e,t) ← DynamicSyntax.Read.request ts
    return (.evaluation e,t)
  | .source => fun ts => do
    let (s,t) ← literal "source" ts
    return (.source s,t)
  | .deferred => fun ts => do
    let (s,t) ← literal "defer" ts
    return (.deferred s,t)

end JsProof.Test262.DynamicDormant
