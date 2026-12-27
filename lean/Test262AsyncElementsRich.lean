import Test262AsyncElementsRead
import Test262PrivateGenerator

/-!
The class lexer admits division, whereas the public fields and private
generator lexer admits computed keys, array arguments and delegated yield.
Only the fixed, ordinary wrapper tokens cross between these grammars.
Private names, escaped identifiers and brackets stay with their original
reader. Each split uses a syntactic delimiter checked by the next reader.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes

inductive Extra where
  | fields (subject : Fields.Subject) (checks : List Fields.Check)
  | privateGenerators (subject : PrivateGenerator.Subject) (checks : List PrivateGenerator.Check)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Rich where
  method : Entry
  expected : Datum
  body : Extra
  deriving Repr, DecidableEq, Lean.ToExpr

def wrapperKind : Fields.Kind → Option Classes.Kind
  | .word s => some (.word s)
  | .natural n => some (.natural n)
  | .text s => some (.text s)
  | .lc => some .lc
  | .rc => some .rc
  | .lp => some .lp
  | .rp => some .rp
  | .comma => some .comma
  | .semi => some .semi
  | .dot => some .dot
  | .assign => some .assign
  | .star => some .times
  | .bang => some .bang
  | .colon => some .colon
  | .lb | .rb | .escaped _ => none

def wrapperToken (t : Fields.Token) : Option Classes.Token := do
  return ⟨← wrapperKind t.kind,t.line⟩

-- The method body contains a single literal. The first closing brace
-- therefore ends that body. Two consecutive closing braces end the
-- local $DONE declaration, since the probe options use a closing paren.
def collect (double : Bool) (rev : Tokens) : Fields.Tokens → Option (Tokens × Fields.Tokens)
  | [] => none
  | ⟨.rc,line⟩ :: rest => do
    let rev : Tokens := ⟨.rc,line⟩ :: rev
    if !double then return (rev.reverse,rest)
    if let ⟨.rc,line'⟩ :: tail := rest then return ((⟨.rc,line'⟩ :: rev).reverse,tail)
    collect double rev rest
  | t :: ts => do collect double ((← wrapperToken t) :: rev) ts

def classPrefix (ts : PrivateGenerator.Tokens) :
    Option (List Fields.Binding × Bool × Entry × PrivateGenerator.Tokens) := do
  let (plain,rest) := PrivateGenerator.front 64 ts
  let (pre,plain) ← Fields.prelude 9 plain
  guard (pre.all (fun b => b.name == "x" || b.name == "y" || b.name == "fn"))
  let (head,tail) ← collect false [] plain
  let (start,ts) ← classStart head
  let (e,[]) ← entry ts | none
  let expression := start.head? == some (.word "var")
  return (pre,expression,e,tail.map PrivateGenerator.Token.visible ++ rest)

def checkList (rev : Fields.Tokens) : Fields.Tokens → Option Fields.Tokens
  | [] => none
  | ⟨.rc,line⟩ :: ⟨.word "return",line'⟩ :: tail => do
    let suffix := (⟨.rc,line⟩ :: ⟨.word "return",line'⟩ :: tail : Fields.Tokens)
    finish (← suffix.mapM wrapperToken)
    return rev.reverse
  | t :: ts => checkList (t :: rev) ts

def envelope (expr : Bool) (e : Entry) (ts : Fields.Tokens) :
    Option (Datum × Fields.Tokens) := do
  let tail ← if expr then Fields.statementEnd ts else some ts
  let (head,rest) ← collect true [] tail
  let (expected,[]) ← callback e (← beforeCall e head) | none
  return (expected,← checkList [] rest)

def fieldOnly : Fields.Check → Bool
  | .same .. => false
  | .own .. | .property _ => true

def fieldBody (pre : List Fields.Binding) (expr : Bool) (e : Entry) (ts : Fields.Tokens) :
    Option Rich := do
  let ([],items,tail) ← Fields.elements [] [] 64 ts | none
  guard (!items.isEmpty)
  let (expected,rest) ← envelope expr e tail
  let checks ← Fields.checks 64 rest
  guard (checks.all fieldOnly && checks.any Fields.Check.descriptor)
  let subject : Fields.Subject := ⟨pre,"C",expr,[e.member],items,some "c"⟩
  return ⟨e,expected,.fields subject checks⟩

def generatorBody (expr : Bool) (e : Entry) (ts : PrivateGenerator.Tokens) : Option Rich := do
  let (members,tail) ← PrivateGenerator.readMembers {publicMethods := [e.member]} 64 ts
  guard (members.valid && members.fields.isEmpty && members.publicMethods.length == 1 &&
    members.getters.all (fun g => g.name != "m"))
  let (expected,rest) ← envelope expr e (← PrivateGenerator.visible tail)
  let checks ← PrivateGenerator.checks 64 rest
  guard (!checks.isEmpty && checks.all PrivateGenerator.Check.invoked)
  let subject : PrivateGenerator.Subject := ⟨"C",expr,members,"c"⟩
  return ⟨e,expected,.privateGenerators subject checks⟩

def rich (ts : PrivateGenerator.Tokens) : Option Rich := do
  let (pre,expr,e,ts) ← classPrefix ts
  if let some visible := PrivateGenerator.visible ts then return ← fieldBody pre expr e visible
  guard pre.isEmpty
  generatorBody expr e ts

end JsProof.Test262.AsyncElements
