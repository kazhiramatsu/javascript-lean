import Test262SmStrictSyntaxShell
import TestNegativeTargetsGrammar
import TestNegativeNames

/-!
Closed identifier and binding forms. AssignmentTargetType is preserved under an arbitrary number of grouping parentheses. Catch and for-in patterns each introduce exactly the named restricted binding. The optional preceding binding x is always distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open JsProof.Test262.Negative

inductive Id where
  | eval | arguments
  deriving Repr, DecidableEq

def Id.name : Id → String
  | .eval => "eval"
  | .arguments => "arguments"

def Id.binding (x : Id) : Names.Requirement := ⟨.binding,⟨x.name,false⟩⟩

theorem binding_iff {x : Id} {strict : Bool} :
    Names.Permitted strict x.binding ↔ strict = false := by
  constructor
  · intro ok
    cases strict with
    | false => rfl
    | true =>
      have bad := ok.writable rfl rfl
      cases x <;> cases bad
  · intro sloppy
    subst strict
    cases x <;> exact ⟨rfl,(fun h => nomatch h),fun h => nomatch h⟩

inductive Operator where
  | assign | plusAssign | pre (up : Bool) | post (up : Bool)
  deriving Repr

def Operator.use : Operator → Targets.Use
  | .assign => .assign .ordinary
  | .plusAssign => .assign .compound
  | .pre _ => .prefixUpdate
  | .post _ => .postfixUpdate

def lhs (depth : Nat) : Targets.Target :=
  match depth with
  | 0 => .atom .restricted
  | d+1 => .grouped (lhs d)

theorem write_error (strict : Bool) (op : Operator) (depth : Nat) :
    Targets.invalid strict op.use (lhs depth) = strict := by
  induction depth with
  | zero => rfl
  | succ d ih => exact ih

theorem write_iff {strict : Bool} {op : Operator} {depth : Nat} :
    Targets.Permitted strict op.use (lhs depth) ↔ strict = false := by
  constructor
  · intro ok
    exact (write_error strict op depth).symm.trans ok.valid
  · intro h
    exact Targets.invalid_complete ((write_error strict op depth).trans h)

inductive Pattern where
  | bare | array | field
  deriving Repr

inductive Binding where
  | catchParam (pattern : Pattern)
  | enumerate (pattern : Pattern)
  | variable (tag : String) (afterX : Bool)
  deriving Repr

structure Target where
  name : Id
  site : Sum Binding (Operator × Nat)
  deriving Repr

def Target.Legal (t : Target) (strict : Bool) : Prop :=
  match t.site with
  | .inl _ => Names.Permitted strict t.name.binding
  | .inr (op,d) => Targets.Permitted strict op.use (lhs d)

def Target.rejected (t : Target) (strict : Bool) : Bool :=
  match t.site with
  | .inl _ => (Names.violation strict t.name.binding).isSome
  | .inr (op,d) => Targets.invalid strict op.use (lhs d)

theorem Target.legal_iff (t : Target) (strict : Bool) :
    t.Legal strict ↔ strict = false := by
  obtain ⟨x,b|⟨op,d⟩⟩ := t
  · exact binding_iff
  · exact write_iff

theorem Target.rejected_iff (t : Target) (strict : Bool) :
    t.rejected strict = true ↔ ¬ t.Legal strict := by
  rw [t.legal_iff]
  obtain ⟨x,b|⟨op,d⟩⟩ := t
  · change (Names.violation strict x.binding).isSome = true ↔ _
    cases x <;> cases strict <;> decide
  · change Targets.invalid strict op.use (lhs d) = true ↔ _
    rw [write_error]; cases strict <;> decide

def id : Tokens → Option (Id × Tokens)
  | ⟨.word "eval",_⟩::ts => some (.eval,ts)
  | ⟨.word "arguments",_⟩::ts => some (.arguments,ts)
  | _ => none

def pattern (ts : Tokens) : Option (Pattern × Id × Tokens) := do
  if let some ts := take [.lb] ts then
    let (x,ts) ← id ts
    return (.array,x,← take [.rb] ts)
  if let some ts := take [.lc,.word "x",.colon] ts then
    let (x,ts) ← id ts
    return (.field,x,← take [.rc] ts)
  let (x,ts) ← id ts
  pure (.bare,x,ts)

def grouped : Nat → Tokens → Option (Id × Nat × Tokens)
  | 0,_ => none
  | n+1,⟨.lp,_⟩::ts => do
    let (x,d,ts) ← grouped n ts
    pure (x,d+1,← take [.rp] ts)
  | _+1,ts => do
    let (x,ts) ← id ts
    pure (x,0,ts)

def update (ts : Tokens) : Option (Bool × Tokens) := do
  if let some ts := take [.increment] ts then return (true,ts)
  pure (false,← take [decrement] ts)

def writeForm (ts : Tokens) : Option (Target × Tokens) := do
  if let some (up,ts) := update ts then
    let (x,d,ts) ← grouped (ts.length+1) ts
    return (⟨x,.inr (.pre up,d)⟩,← finish ts)
  let (x,d,ts) ← grouped (ts.length+1) ts
  if let some ts := take [.eq,.number 1] ts then
    return (⟨x,.inr (.assign,d)⟩,← finish ts)
  if let some ts := take [.addEq,.number 1] ts then
    return (⟨x,.inr (.plusAssign,d)⟩,← finish ts)
  let (up,ts) ← update (← tight ts)
  pure (⟨x,.inr (.post up,d)⟩,← finish ts)

def readTarget (ts : Tokens) : Option (Target × Tokens) := do
  if let some ts := take [.word "try",.lc,.rc,.word "catch",.lp] ts then
    let (pattern,x,ts) ← pattern ts
    return (⟨x,.inl (.catchParam pattern)⟩,← take [.rp,.lc,.rc] ts)
  if let some ts := take [.word "for",.lp,.word "let"] ts then
    let (pattern,x,ts) ← pattern ts
    let ts ← take [.word "in",.lb,.rb,.rp,.word "break"] ts
    return (⟨x,.inl (.enumerate pattern)⟩,← finish ts)
  if let ⟨.word tag,_⟩::rest := ts then
    if tag == "let" || tag == "const" || tag == "var" then
      let init := if tag == "const" then [Lexeme.eq,.word "undefined"] else []
      let (many,rest) := match take ([.word "x"] ++ init ++ [.comma]) rest with
        | some r => (true,r)
        | none => (false,rest)
      let (x,ts) ← id rest
      return (⟨x,.inl (.variable tag many)⟩,← finish (← take init ts))
  writeForm ts

end JsProof.Test262.SmStrictSyntax
