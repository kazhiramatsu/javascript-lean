import Test262FunctionNameProperty

/-! A method site chooses the receiver side, enumerability, role,
method form and formal list. The selection precedes all expected names.
The bodies are empty and are not invoked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

inductive Placement where
  | object | prototype | staticSide
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Mode where
  | regular | generator | asyncFn | getter | setter
  deriving Repr, Lean.ToExpr, DecidableEq

structure Plan where
  place : Placement
  mode : Mode
  deriving Repr, Lean.ToExpr, DecidableEq

def Mode.role : Mode → Role
  | .getter => .getter
  | .setter => .setter
  | _ => .data

def Mode.code : Mode → FunctionMetadata.FunctionValue
  | .setter => ⟨.regular,none,[⟨"v",none⟩],true⟩
  | .generator => ⟨.generator,none,[],true⟩
  | _ => ⟨.regular,none,[],true⟩

def Mode.field : Mode → Key
  | .getter => key "get"
  | .setter => key "set"
  | _ => key "value"

def Plan.access (p : Plan) (k : Name) :=
  p.mode.role.slot k.id (p.place == .object)

def Plan.fields (r : Render) (p : Plan) :=
  FunctionNameProperty.titleSlot r p.mode.code p.mode.role

def Plan.name (r : Render) (p : Plan) (k : Name) :=
  p.mode.code.title (k.display r) p.mode.role

theorem styled (p : Plan) (r : Render) (k : Name) :
    p.name r k = p.mode.role.decorate (k.display r) := by
  obtain ⟨_,mode⟩ := p
  cases mode <;> rfl

theorem arity (m : Mode) : m.code.arity = (if m = .setter then 1 else 0) := by
  cases m <;> rfl

end JsProof.Test262.FunctionNameMethod
