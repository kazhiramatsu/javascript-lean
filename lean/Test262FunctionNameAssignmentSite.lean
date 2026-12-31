import Test262FunctionNameAssignmentResolution
import ObjectArrayCreate

/-! ECMA-262 §§8.4.3–4, 13.15.2 and 14.3. A parenthesized
assignment target does not pass IsIdentifierRef. A logical RHS or a
previously saved function reference is not an anonymous definition. -/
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

inductive Site where
  | localVar | scriptVar | withVar
  | self | rhs | param | lexicalShadow | outerParam | nested | outerLexical
  | paren | logical | prop | literal | element | copy
  | varDecl | lexical | constant
  deriving Repr, Lean.ToExpr

def Site.hint : Site → Text
  | .localVar => (FunctionMetadata.Destination.plain "assignment").hint
  | .scriptVar => (FunctionMetadata.Destination.plain "globalVar").hint
  | .withVar => (FunctionMetadata.Destination.plain "dynamic").hint
  | .self => []
  | .rhs => (FunctionMetadata.Destination.plain "namedLambda").hint
  | .param | .lexicalShadow => FunctionMetadata.ascii "param1"
  | .outerParam => FunctionMetadata.ascii "param2"
  | .nested => FunctionMetadata.ascii "nextedLexical1"
  | .outerLexical => FunctionMetadata.ascii "nextedLexical2"
  | .paren => (FunctionMetadata.Destination.grouped "inParen").hint
  | .logical | .element | .copy => []
  | .prop => (FunctionMetadata.Destination.property "obj" "prop").hint
  | .literal => (FunctionMetadata.Destination.property "obj" "literal").hint
  | .varDecl => FunctionMetadata.ascii "varDecl"
  | .lexical => FunctionMetadata.ascii "lexical"
  | .constant => FunctionMetadata.ascii "constLexical"

def lambda : Form := ⟨.regular,some "namedLambda"⟩
def Site.input : Site → Form → Form
  | .self,_ => lambda
  | _,f => f

def Site.result (k : Site) (f : Form) := title (k.input f) k.hint

theorem retained (f : Form) :
    Site.self.result f = FunctionMetadata.ascii "namedLambda" ∧
    Site.copy.result f = Site.element.result f := ⟨rfl,rfl⟩

theorem suppressed (f : Form) (free : f.label = none) :
    Site.paren.result f = [] ∧ Site.logical.result f = [] ∧
    Site.prop.result f = [] ∧ Site.copy.result f = [] :=
  ⟨FunctionNameFor.anonymous free _,FunctionNameFor.anonymous free _,
    FunctionNameFor.anonymous free _,FunctionNameFor.anonymous free _⟩

def listObj (v : V) := Arrays.build (some 0) 1 [some v]
def listHeap (v : V) : FunctionSurface.Store := ⟨[{}, {}, listObj v],()⟩

def ReadBack (v : V) :=
  Arrays.literal (some 0) [some v] = some (listObj v) ∧
  Get FunctionNameFor.noGetter (listHeap v) 2 (key "0") (.object 2) 1
    (.normal v,listHeap v) ∧ Bound v

theorem read_back (v : V) : ReadBack v := ⟨rfl,get_iff.mpr rfl,bound _⟩

end JsProof.Test262.FunctionNameAssignment
