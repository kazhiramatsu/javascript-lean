import Test262SmStrictSyntaxCompile

/-!
Parentheses recurse in the strict delete early error. A Use Strict Directive inside a preceding function declaration cannot turn the following statement into strict code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictControl
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

abbrev lex := SmGeneratorSyntax.lex
abbrev Program := SmStrictSyntax.Program
abbrev parse := SmStrictSyntax.parse

inductive Term where
  | identifier (depth : Nat)
  | property
  | value
  | scoped
  deriving DecidableEq, Repr

inductive Site where
  | top
  | nested (directive : Bool)
  | after (directive : Bool)
  deriving DecidableEq, Repr

structure Form where
  strict : Bool
  site : Site
  term : Term
  deriving Repr

def Site.effective (outer : Bool) : Site → Bool
  | .top | .after _ => outer
  | .nested directive => mode outer directive

def reject (strict : Bool) : Term → Bool
  | .identifier _ | .scoped => strict
  | _ => false

def Form.invalid (f : Form) := reject (f.site.effective f.strict) f.term

def Form.Legal (f : Form) := f.site.effective f.strict = false ∨
  f.term = .property ∨ f.term = .value

theorem legal_iff (f : Form) : f.invalid = false ↔ f.Legal := by
  unfold Form.invalid Form.Legal
  cases f.site.effective f.strict <;> cases f.term <;>
    simp only [reject, Bool.true_eq_false, or_true, or_false,
      reduceCtorEq]

theorem grouped (strict : Bool) (depth : Nat) :
    reject strict (.identifier (depth+1)) = reject strict (.identifier depth) := rfl

theorem inner {outer directive : Bool} :
    Site.effective outer (.nested directive) = true ↔ outer = true ∨ directive = true :=
  SmStrictSyntax.strict_iff

theorem isolated (outer directive : Bool) : Site.effective outer (.after directive) = outer := rfl

def parenthesized : Nat → Tokens → Option (Nat × Tokens)
  | 0,_ => none
  | n+1,⟨.lp,_⟩::ts => do
    let (d,ts) ← parenthesized n ts
    pure (d+1,← take [.rp] ts)
  | _+1,⟨.word "x",_⟩::ts => some (0,ts)
  | _,_ => none

def statement (ts : Tokens) : Option (Term × Tokens) := do
  if let some ts := take [.word "with",.lp,.number 1,.rp,.lc,.rc] ts then
    return (.scoped,ts)
  let ts ← take [.word "delete"] ts
  if let some ts := take [.word "Object",.lp,.rp] ts then
    return (.value,← finish ts)
  if let some ts := take [.word "x",.dot,.word "y"] ts then
    return (.property,← finish ts)
  let (d,ts) ← parenthesized (ts.length+1) ts
  pure (.identifier d,← finish ts)

def form : Shape Form := fun strict ts => do
  if let some ts := take [.word "function",.word "f",.lp,.rp,.lc] ts then
    let (own,ts) := prologue ts
    if let some ts := take [.rc,.semi] ts then
      let (op,[]) ← statement ts | none
      return ⟨strict,.after own,op⟩
    let (op,t) ← statement ts
    let [] ← take [.rc] t | none
    return ⟨strict,.nested own,op⟩
  let (op,[]) ← statement ts | none
  pure ⟨strict,.top,op⟩

end JsProof.Test262.SmStrictControl
