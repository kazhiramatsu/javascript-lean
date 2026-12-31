import Test262FunctionAnonymousBindingBody

/-! The only ambient name queried here is absent or a callable reference. CreateDynamicFunction captures the constructor realm's environment. A successful PerformEval of empty source exits before declaration instantiation, so the next reference still resolves on the enclosing chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAnonymousBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)

abbrev Env := Environment ObjectId

structure Scope where
  caller : Env
  realm : Env

def outer (e : Scope) : Env := descend .direct e.realm

inductive Performs : Text → Env → Datum → Env → Prop where
  | empty : Performs [] e .undef e

def inside (e : Env) (self : ObjectId) (binding : Bool) : Env :=
  if binding then named .direct self e else descend .direct e

def lookup (e : Scope) (self : ObjectId) : Code → Option ObjectId
  | .read => AsyncNamedScope.get (outer e)
  | .closure binding _ => AsyncNamedScope.get (inside (outer e) self binding)

theorem no_local (e : Scope) (self : ObjectId) :
    lookup e self .read = AsyncNamedScope.get e.realm := rfl

theorem captured (e : Scope) (self : ObjectId) (d : Bool) :
    lookup e self (.closure false d) = AsyncNamedScope.get e.realm := rfl

theorem name (e : Scope) (self : ObjectId) (d : Bool) :
    lookup e self (.closure true d) = some self := AsyncNamedScope.get_name .direct self (outer e)

theorem eval_frame (e : Scope) (self : ObjectId) (bound : Bool)
    {v next} (step : Performs [] (inside (outer e) self bound) v next) :
    v = .undef ∧ AsyncNamedScope.get next = lookup e self (.closure bound false) := by
  cases step
  exact ⟨rfl,rfl⟩

theorem independent (a b g : Env) (self : ObjectId) (c : Code) :
    lookup ⟨a,g⟩ self c = lookup ⟨b,g⟩ self c := rfl

def typeof (ref : Option ObjectId) : Datum :=
  .text (ascii (if ref.isSome then "function" else "undefined"))

def observed : Code → Datum
  | .closure true _ => .text (ascii "function")
  | _ => .text (ascii "undefined")

theorem actual {e : Scope} (absent : AsyncNamedScope.get e.realm = none)
    (self : ObjectId) (c : Code) : typeof (lookup e self c) = observed c := by
  cases c with
  | read => rw [no_local,absent]; rfl
  | closure b d =>
    cases b with
    | false => rw [captured,absent]; rfl
    | true => rw [name]; rfl

end JsProof.Test262.FunctionAnonymousBinding
