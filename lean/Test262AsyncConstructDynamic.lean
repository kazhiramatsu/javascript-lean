import Test262AsyncFromSyncAssertions
import Test262AsyncMetaRealm

/-!
ECMA-262 (16th edition) §§20.2.1.1.1, 15.6 and 27.4.1.
String compilation is enabled for this profile. No coercible objects or
non-String constructor arguments are accepted. Known invalid initializers
produce SyntaxError. Unsupported syntax produces no result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open Values (Text)
open AsyncFromSync (take tight numberToken)
open GeneratorMeta (Code unpack)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

/-- Dynamic strings have separate parse goals. Limit source characters
    to ASCII and exclude slash so comments cannot cross a boundary. -/
def tokenize (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128 && u != 47))
  Runtime.Lex.scan false (s.length+1) false (s.map Char.ofNat)

inductive Feature where
  | awaiting (n : Nat) | yielding
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Formals where
  | plain (names : List String)
  | initializer (rhs : Feature)
  deriving Repr, Lean.ToExpr

inductive Body where
  | basic (code : GeneratorMeta.Body)
  | assign (rhs : Feature)
  | increment (n : Nat)
  deriving Repr, Lean.ToExpr

def special : Tokens → Option Feature
  | [⟨.word "await",_⟩,⟨.number n,_⟩] => some (.awaiting n)
  | [⟨.word "yield",_⟩] => some .yielding
  | _ => none

def formals : Tokens → Option Formals
  | [] => some (.plain [])
  | [⟨.word "x",_⟩,⟨.comma,_⟩,⟨.word "y",_⟩] => some (.plain ["x","y"])
  | ⟨.word "x",_⟩::⟨.eq,_⟩::ts => Formals.initializer <$> special ts
  | _ => none

def body : Tokens → Option Body
  | [] => some (.basic .empty)
  | ⟨.word "x",_⟩::⟨.eq,_⟩::ts => Body.assign <$> special ts
  | ⟨.word "yield",_⟩::⟨.number n,false⟩::ts => do
    let [] ← AsyncFromSync.finish ts | none
    pure (.basic (.yieldNumber n))
  | ⟨.word "yield",_⟩::⟨.word "x",false⟩::⟨.plus,_⟩::⟨.word "y",_⟩::ts => do
    let [] ← AsyncFromSync.finish ts | none
    pure (.basic (.yieldSum "x" "y"))
  | ⟨.word "calls",_⟩::⟨.addEq,_⟩::⟨.number n,_⟩::ts => do
    let [] ← AsyncFromSync.finish ts | none
    pure (.increment n)
  | _ => none

inductive Product where
  | executable (code : Code)
  | assignment (rhs : Feature)
  | increment (n : Nat)
  | syntaxError (rhs : Feature)
  deriving Repr, Lean.ToExpr

/-- The initializer forms parse as FormalParameters[+Yield,+Await].
    The early error comes from the complete function expression. -/
def assemble : Formals → Body → Option Product
  | .initializer e,_ => some (.syntaxError e)
  | .plain names,.basic b => some (.executable ⟨names,b⟩)
  | .plain [],.assign e => some (.assignment e)
  | .plain [],.increment n => some (.increment n)
  | _,_ => none

def partition := GeneratorMeta.Dynamic.partition

def compile (args : List Text) : Option Product := do
  let (p,b) := partition args
  let names ← formals (← tokenize p)
  let code ← body (← tokenize (10::(b ++ [10])))
  assemble names code

theorem separate {args : List Text} {out : Product} (h : compile args = some out) :
    ∃ pt bt parameters code, tokenize (partition args).1 = some pt ∧
      tokenize (10::((partition args).2 ++ [10])) = some bt ∧
      formals pt = some parameters ∧ body bt = some code ∧
      assemble parameters code = some out := by
  unfold compile at h
  obtain ⟨pt,tokP,h⟩ := unpack h
  obtain ⟨params,readP,h⟩ := unpack h
  obtain ⟨bt,tokB,h⟩ := unpack h
  obtain ⟨code,readB,h⟩ := unpack h
  exact ⟨pt,bt,params,code,tokP,tokB,readP,readB,h⟩

theorem error_iff {parameters : Formals} {code : Body} {rhs : Feature} :
    assemble parameters code = some (.syntaxError rhs) ↔ parameters = .initializer rhs := by
  constructor
  · intro h
    cases parameters with
    | initializer _ => cases h; rfl
    | plain names => cases names <;> cases code <;> cases h
  · intro h; rw [h]; rfl

theorem early_error {args : List Text} {rhs : Feature}
    (h : compile args = some (.syntaxError rhs)) :
    ∃ pt bt code, tokenize (partition args).1 = some pt ∧
      tokenize (10::((partition args).2 ++ [10])) = some bt ∧
      formals pt = some (.initializer rhs) ∧ body bt = some code := by
  obtain ⟨pt,bt,p,b,u,v,r,c,h⟩ := separate h
  rw [error_iff.mp h] at r
  exact ⟨pt,bt,b,u,v,r,c⟩

theorem body_allowed (f : Feature) :
    assemble (.plain []) (.assign f) = some (.assignment f) ∧
    assemble (.initializer f) (.basic .empty) = some (.syntaxError f) := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncConstruct
