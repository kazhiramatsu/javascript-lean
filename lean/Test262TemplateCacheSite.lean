import Test262TemplateCacheInvoke

/-!
A function body's parsed node survives repeated calls and creation of
new closures from the same definition. Another syntax occurrence, direct
eval and CreateDynamicFunction are separate source nodes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open Invoke (Code Env Arg closure allocated invoke Called invoke_iff)

inductive Globals where
  | none | one | two
  deriving Repr, Lean.ToExpr

inductive Caller where
  | script | named | factory
  deriving Repr, Lean.ToExpr

inductive Later where
  | same
  | another (code : Code)
  | direct (source : Text)
  | construct (source : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  globals : Globals
  caller : Caller
  body : Code
  later : Later
  nonNullChecks : Bool
  expectSame : Bool
  deriving Repr, Lean.ToExpr

def Later.dynamic : Later → Bool
  | .direct _ | .construct _ => true
  | _ => false

def original : Site := ⟨0,0,0⟩
def duplicate : Site := ⟨0,0,1⟩
def compiled : Site := ⟨0,1,0⟩

def Later.location : Later → Site
  | .same => original
  | .another _ => duplicate
  | .direct _ | .construct _ => compiled

def Later.reused : Later → Bool
  | .same => true
  | _ => false

theorem same_node (later : Later) : original = later.location ↔ later.reused = true := by
  cases later <;> constructor <;> intro eq <;> first | rfl | cases eq

namespace Read
def arg : Reader Arg
  | ⟨.number n,_⟩::ts => do
    guard (n ≤ 9007199254740991)
    pure (.value (num n),ts)
  | ⟨.word x,_⟩::ts => do
    guard (x = "a" ∨ x = "b")
    pure (.name x,ts)
  | _ => none

def tag : Reader Code := fun ts => do
  TemplateValues.Read.literal arg (← take [.word "tag"] ts)

def returned : Reader Code := fun ts => do
  let (code,t) ← tag (← AsyncFromSync.start "return" ts)
  pure (code,← take [.semi] t)

end Read

def Program.following (p : Program) : Option Code :=
  match p.later with
  | .same => some p.body
  | .another code => some code
  | .direct s => scriptText Read.tag s
  | .construct s => scriptText Read.returned s

inductive Next (body : Code) : Later → Code → Prop where
  | again : Next body .same body
  | different : Next body (.another code) code
  | direct : scriptText Read.tag source = some code → Parsed Read.tag source code →
      Next body (.direct source) code
  | construct : scriptText Read.returned source = some code → Parsed Read.returned source code →
      Next body (.construct source) code

theorem following_iff : Program.following p = some code ↔ Next p.body p.later code := by
  cases p with
  | mk g c b later n s =>
    cases later <;> constructor <;> intro ok
    · cases ok; exact .again
    · cases ok; rfl
    · cases ok; exact .different
    · cases ok; rfl
    · exact .direct ok (parsed ok)
    · cases ok; assumption
    · exact .construct ok (parsed ok)
    · cases ok; assumption

/-- In the dynamic constructor, the formal parameters are fixed and
distinct. Its body has no directives or declarations and cannot capture
the caller's lexical environment. The two Numbers come from the actual
arguments passed at the immediately following ordinary call. -/
def dynamicEnv (tag : V) : Env
  | "tag" => some tag
  | "a" => some (num 1)
  | "b" => some (num 2)
  | _ => none

theorem dynamic_slots (tag : V) :
    dynamicEnv tag "tag" = some tag ∧ dynamicEnv tag "a" = some (num 1) ∧
    dynamicEnv tag "b" = some (num 2) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.TemplateCache
