import Test262CallerPolicyLex
import Test262DirectivePrologue

/-!
Keep the strict Script case, the assertion callbacks and the unguarded legacy reads separate. A direct eval inherits strictness. Neither indirect eval nor the dynamic Function constructor inherits the creator's strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

inductive Mode where
  | strict | direct | generated | legacy | legacyGenerated
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.strictScript : Mode → Bool
  | .strict => true
  | _ => false

def Mode.needsExtension : Mode → Bool
  | .legacy | .legacyGenerated => true
  | _ => false

inductive Head where
  | declaration | variable | immediate
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Way where
  | apply | call | bind
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Arg where
  | omitted | nil | undef | object | global | top
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Via where
  | named
  | eval
  | function (construct : Bool)
  | dispatch (op : Way) (receiver : Arg)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Helper where
  | variable | dynamic | getter | bound
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Code where
  | strictCall
  | evalF
  | returnF
  | helper
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | inactive (name : String)
  | active (owner : Head) (construct : Bool)
  | dynamic (construct : Bool)
  | pair (outer inner : Head) (inside : Bool)
  | accessor (literal : Bool) (write : Option Nat)
  | through (bridge : Via)
  | alternate (helper : Helper)
  | evaluate (indirect : Bool)
  | wrapper (bridge : Via)
  deriving Repr, DecidableEq, Lean.ToExpr

def Via.code : Via → Option Code
  | .eval => some .evalF
  | .function _ => some .returnF
  | _ => none

def Form.code : Form → Option Code
  | .dynamic _ | .evaluate _ => some .strictCall
  | .through v | .wrapper v => v.code
  | .alternate .dynamic => some .helper
  | _ => none

def Form.legacy : Form → Bool
  | .evaluate _ | .wrapper _ => true
  | _ => false

def Form.mode : Form → Mode
  | .inactive _ => .strict
  | p =>
    if p.legacy then
      if p.code.isSome then .legacyGenerated else .legacy
    else
      if p.code.isSome then .generated else .direct

inductive SourceKind where
  | directEval | indirectEval | function (construct : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def Via.kind : Via → Option SourceKind
  | .eval => some .directEval
  | .function c => some (.function c)
  | _ => none

def Form.kind : Form → Option SourceKind
  | .dynamic c => some (.function c)
  | .evaluate indirect => some (if indirect then .indirectEval else .directEval)
  | .through v | .wrapper v => v.kind
  | .alternate .dynamic => some (.function false)
  | _ => none

structure Program where
  form : Form
  source : Option Text := none
  deriving Repr, DecidableEq, Lean.ToExpr

def through (legacy : Bool) (bridge : Via) (source : Option Text := none) : Program :=
  ⟨if legacy then .wrapper bridge else .through bridge,source⟩

def directiveBody (flag : Bool) : Directive.Body :=
  if flag then [.literal (ascii "use strict") true,.other] else [.other]

def localStrict (parent own : Bool) := Directive.effective parent (directiveBody own)

theorem inherited_mode (parent own : Bool) :
    localStrict parent own = true ↔ parent = true ∨ own = true := by
  cases parent <;> cases own <;> decide

def SourceKind.context (kind : SourceKind) (caller : Bool) : Bool :=
  match kind with
  | .directEval => caller
  | .indirectEval | .function _ => false

def Code.strict : Code → Bool
  | .strictCall => true
  | _ => false

def SourceKind.strict (kind : SourceKind) (caller : Bool) (body : Code) :=
  localStrict (kind.context caller) body.strict

theorem function_mode (c caller : Bool) (code : Code) :
    (SourceKind.function c).strict caller code = code.strict := by
  cases code <;> rfl

theorem eval_modes (caller : Bool) (code : Code) :
    SourceKind.directEval.strict caller code = true ↔ caller = true ∨ code.strict = true :=
  inherited_mode caller code.strict

theorem indirect_mode (caller : Bool) (code : Code) :
    SourceKind.indirectEval.strict caller code = code.strict := by cases code <;> rfl

end JsProof.Test262.CallerPolicy
