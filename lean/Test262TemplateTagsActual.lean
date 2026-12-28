import Test262TemplateCache
import Test262ArrowCapture
import Test262CallArgumentsDetach

/-!
Evaluate the template object first and the substitution expressions in source order. No conversion of an object or function to a string occurs. Only the length of the arguments object is inspected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTags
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
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open TemplateSteps (collect collect_iff Collected)


abbrev Mode := Destructuring.Write.Modes

/-- The parser restricts references to the data bindings of the caller
and the one ordinary zero-argument function with a constant return. -/
inductive Term where
  | load (name : String)
  | call
  deriving Lean.ToExpr

abbrev Code := Literal Term

structure Environment where
  vars : Object
  fn : ObjectId
  result : Text

/-- The only call in a substitution is the constant-return function
whose ordinary object was created during declaration instantiation. -/
def returned (env : Environment) : V := .primitive (.text env.result)

def evaluate (env : Environment) : TemplateExpressions.Flow.Eval Term Unit
  | .load x,h => do pure (.normal (← global env.vars x),h)
  | .call,h => do
    guard (global env.vars "fn" = some (Objects.Value.object env.fn))
    guard (h.node env.fn = some (FunctionNew.ordinaryFunction "fn" 0 5))
    pure (.normal (returned env),h)

inductive Evaluates (env : Environment) : Term → Store → Outcome Unit V → Prop where
  | read : global env.vars x = some v → Evaluates env (.load x) h (.normal v,h)
  | call : global env.vars "fn" = some (Objects.Value.object env.fn) →
    h.node env.fn = some (FunctionNew.ordinaryFunction "fn" 0 5) →
    Evaluates env .call h (.normal (returned env),h)

theorem evaluate_iff (env x h out) :
    evaluate env x h = some out ↔ Evaluates env x h out := by
  constructor
  · intro ok
    cases x with
    | load name =>
      obtain ⟨v,read,ok⟩ := unpack ok
      cases ok
      exact .read read
    | call =>
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,fn,ok⟩ := unpack ok
      cases ok
      exact .call (allowed read) (allowed fn)
  · intro ok
    cases ok with
    | read hit => exact repack hit rfl
    | call hit fn => exact repack (permit hit) (repack (permit fn) rfl)

def site (n : Nat) : Site := ⟨0,0,n⟩

structure Application where
  id : ObjectId
  args : List V
  after : State

def Application.actual (a : Application) := Objects.Value.object a.id :: a.args

def applyTag (env : Environment) (w : State) (n : Nat) (l : Code) :
    Option Application := do
  let (i,t) ← request w (site n) base l.parts
  let (values,_) ← collect (evaluate env) l.rest t.heap
  pure ⟨i,values,t⟩

theorem frame (ok : Collected (Evaluates env) xs h vs t) : t = h := by
  induction ok with
  | nil => rfl
  | cons first _ ih => cases first <;> exact ih

structure Applied (env : Environment) (w : State) (n : Nat) (l : Code)
    (a : Application) : Prop where
  issued : Request w (site n) base l.parts a.id a.after
  args : Collected (Evaluates env) l.rest a.after.heap a.args a.after.heap

theorem apply_iff (ok : Coherent w) :
    applyTag env w n l = some a ↔ Applied env w n l a := by
  constructor
  · intro step
    obtain ⟨⟨i,t⟩,get,step⟩ := unpack step
    obtain ⟨⟨values,u⟩,args,step⟩ := unpack step
    cases step
    have read := (collect_iff (evaluate_iff env)).mp args
    cases frame read
    exact ⟨(request_iff ok.valid).mp get,read⟩
  · rintro ⟨get,args⟩
    exact repack ((request_iff ok.valid).mpr get)
      (repack ((collect_iff (evaluate_iff env)).mpr args) rfl)

theorem Applied.length (used : Applied env w n l a) :
    a.actual.length = l.parts.length := by
  rw [Application.actual,List.length_cons,used.args.size,Literal.size,
    Literal.arguments,List.length_map]

theorem Applied.count (used : Applied env w n l a) (strict : Bool) :
    CallArguments.count (CallArguments.make strict a.actual) = some (num l.parts.length) := by
  rw [CallArguments.count_actual,used.length]

end JsProof.Test262.TemplateTags
