import Test262ScopeEvalInstantiation

/-!
The positive parameter programs and the runtime conflict programs contain
an actual decoded eval source. They have distinct syntax and completion
judgments. Neither accepts indirect eval or a replaceable eval binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ScopeEval
open Values Objects

abbrev Capture := ParameterScope.Capture
abbrev Target := ParameterScope.Target
abbrev Check := ParameterScope.Check
abbrev Store := ParameterScope.Store

structure Piece where
  name : String
  text : Option Text
  save : Capture
  deriving Repr, Lean.ToExpr

structure Activation where
  outer : String
  initial : Datum
  probes : List String
  target : Target
  first : Piece
  second : Piece
  body : Option Capture
  checks : List Check
  deriving Repr, Lean.ToExpr

def Activation.formals (p : Activation) := [p.first.name,p.second.name]

def Activation.bindings (p : Activation) :=
  p.formals ++ (p.outer :: (p.probes ++ p.target.names))

def Activation.saved (p : Activation) :=
  [p.first.save.destination,p.second.save.destination] ++
    p.body.toList.map ParameterScope.Capture.destination

def Activation.callable (p : Activation) : Bool :=
  match p.target with
  | .classMember .. | .object (.setter _) => false
  | _ => true

def Activation.valid (p : Activation) : Bool :=
  p.callable && Defaults.Read.unique p.bindings &&
  decide (p.first.text.isSome ≠ p.second.text.isSome) &&
  decide (p.probes = p.saved) &&
  decide (p.first.save.reference = p.outer) &&
  decide (p.second.save.reference = p.outer) &&
  p.body.all (fun c => decide (c.reference = p.outer)) &&
  p.checks.all ParameterScope.Check.invoke &&
  decide (p.checks.map ParameterScope.Check.name = p.probes)

inductive Site where
  | immediate
  | declaration (name : String)
  | arrow (name : String)
  | generator (assigned : Bool) (name iter : String)
  | method (name key : String)
  | genMethod (name key iter : String)
  | getter (name key : String)
  | setter (name key param : String)
  deriving Repr, Lean.ToExpr

def Site.deferred : Site → Bool
  | .generator .. | .genMethod .. => true
  | _ => false

def Site.valid (localName : String) : Site → Bool
  | .generator _ x iter | .genMethod x _ iter => decide (x ≠ iter)
  | .setter _ _ param => decide (param ≠ localName)
  | _ => true

structure Conflict where
  site : Site
  localName : String
  text : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | activation (p : Activation)
  | conflict (p : Conflict)
  deriving Repr, Lean.ToExpr

def Program.valid : Program → Bool
  | .activation p => p.valid
  | .conflict p => p.site.valid p.localName

namespace Read
def evaluation : Reader Text
  | ⟨.word "eval",_⟩::⟨.lp,_⟩::⟨.str text,_⟩::⟨.rp,_⟩::tail => some (text,tail)
  | _ => none
end Read
end JsProof.Test262.ScopeEval
