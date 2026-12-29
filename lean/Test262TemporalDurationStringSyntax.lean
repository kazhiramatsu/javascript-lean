import ObjectTemporalDurationApply
import ObjectTemporalDurationParse
import ObjectTemporalProjection
import Test262TemporalDurationLimit
import Test262TemporalHelpers
import Test262TemporalGetter

/-!
A straight-line Script with fresh const declarations. Inputs are read
from prior constructor bindings. An observed result can have its own
const, read directly by the following assertion. The restricted language
permits no other later use of such result bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationString
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)

inductive Argument where
  | single (value : Text)
  | joined (left right : Text)
  deriving Lean.ToExpr

def Argument.value : Argument → Text
  | .single x => x
  | .joined l r => l ++ r

inductive Call where
  | fromString
  | compare (other : String) (first : Bool)
  | arithmetic (receiver : String) (sub : Bool)
  deriving Lean.ToExpr

def Call.op : Call → TemporalInvalid.Op
  | .fromString => .fromString
  | .compare _ _ => .compare
  | .arithmetic _ sub => if sub then .subtract else .add

inductive Expect where
  | fields (fn : Helper) (xs : List Literal)
  | epoch (n : Int)
  | zero
  deriving Lean.ToExpr

def Expect.helper : Expect → Bool
  | .fields .. => true
  | _ => false

inductive Result where
  | object (v : Payload)
  | zero
  deriving Lean.ToExpr

structure Query where
  result : Option String
  call : Call
  arg : Argument
  expected : Expect
  deriving Lean.ToExpr

inductive Statement where
  | bind (name : String) (x : Input)
  | observe (q : Query)
  deriving Lean.ToExpr

structure Program where
  site : Site
  steps : List Statement
  deriving Lean.ToExpr

abbrev Env := List (String × Option Payload)

def fresh (e : Env) (name : String) := !(e.any fun x => x.1 == name)

def lookup : Env → String → Option Payload
  | [],_ => none
  | (k,v)::xs,n => if n = k then v else lookup xs n

def reserve (e : Env) : Option String → Option Env
  | none => some e
  | some n => if fresh e n then some ((n,none)::e) else none

def eval (e : Env) (s : Site) (d : Duration) : Call → Option Result
  | .fromString => if s.family = .duration then some (.object (.duration d)) else none
  | .compare other _ => do
    let .duration a ← lookup e other | none
    guard (s.family = .duration ∧ a = d)
    return .zero
  | .arithmetic receiver sub => do
    let v ← lookup e receiver
    guard (s.family = v.family)
    return .object (← DurationTime.shift v sub d)

def agree : Result → Expect → Bool
  | .object v,.fields fn xs => TemporalHelpers.check v fn xs
  | .object (.instant n),.epoch m | .object (.zonedUTC n),.epoch m => decide (n = m)
  | .zero,.zero => true
  | _,_ => false

def allowed (helper : Bool) (s : Site) (e : Env) (q : Query) : Bool :=
  decide (q.expected.helper = helper ∧ q.call.op = s.op) &&
    (DurationLiteral.parse q.arg.value).any fun d =>
      d.valid && (eval e s d q.call).any (fun out => agree out q.expected)

def checkSteps (helper : Bool) (s : Site) (seen : Bool) (e : Env) : List Statement → Bool
  | [] => seen
  | .bind name x::xs =>
    fresh e name && decide (x.family = s.family) &&
      x.evaluate.any fun y => checkSteps helper s seen ((name,some y)::e) xs
  | .observe q::xs =>
    allowed helper s e q &&
      (reserve e q.result).any fun next => checkSteps helper s true next xs

def check (helper : Bool) (p : Program) :=
  p.site.target.admitted && checkSteps helper p.site false [] p.steps

end JsProof.Test262.TemporalDurationString
