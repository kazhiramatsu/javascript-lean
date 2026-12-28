import Test262FunctionAccess
import Test262FunctionAliasParse

/-!
ECMA-262 edition 16, CreateDynamicFunction, PerformEval, ordinary calls and Script completion. Distinguish a caught construction failure from a body that runs and a successful constructor that is never called. The two top-level forms require the harness strict Directive Prologue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open Objects (Object Descriptor)
open GeneratorMeta (key num str fn functionProto V unpack repack ascii)
open LexicalDynamic (Frame Body Generated call_eval invoke construct construct_iff callable
  created mapped freshRealm install globalAfter named declare put)
open FunctionAccess (Mode)
open Values (Text)

/-- The formal list is empty in either constructor spelling. In the two-argument
form one whitespace string is parsed as a separate formal-parameter source. -/
inductive Site where
  | topCall | topDeclaration | strictEval | caught | caughtEval
  deriving Lean.ToExpr

def Site.id : Site → String
  | .topCall => "_13_0_12_fun"
  | .topDeclaration => "_13_0_4_17_fun"
  | .strictEval => "_13_0_17_fun"
  | .caught => "_13_0_14_fun"
  | .caughtEval => "_13_0_13_fun"

def Site.top : Site → Bool
  | .topCall | .topDeclaration => true
  | _ => false

def Site.expectsSyntax : Site → Bool
  | .caught | .caughtEval => true
  | _ => false

def Site.caller (s : Site) (strict : Bool) : Bool :=
  match s with
  | .strictEval => true
  | _ => strict

def Site.parameter : Site → Bool
  | .topCall | .caught | .caughtEval => true
  | _ => false

def Site.invoke : Site → Bool
  | .topDeclaration => false
  | _ => true

def Site.mode (s : Site) : Mode := if s.top then .strict else .sloppy

def assignment (directive : Bool) (n : Nat) : Body :=
  ⟨directive,.assign .evaluator n⟩

structure Report where
  global : Object
  completion : V
  metadata : Option Object := none
  /-- Value of the dynamically compiled binding, local or global, before exit. -/
  bound : Option V := none
  activation : Option Frame := none
  caught : Option Runtime.Error := none
  guards : Nat := 0

/-- The generated function keeps the current Realm's global environment.
Call-site variables belong to a distinct caller environment. -/
def launch (s : Site) (caller : Bool) (g : Object) (f : Generated) : Option Report := do
  let g ← if s.top then put g (key s.id) created else pure g
  if s.invoke then
    let (.ok v,t) ← invoke f.body.statement g | none
    pure {global := t.global, completion := v, metadata := some f.metadata,
          bound := some created, activation := some t}
  else
    pure {global := g, completion := (if caller then str "use strict" else .undef), metadata := some f.metadata,
          bound := some created}

def prepare (s : Site) : Option Object :=
  if s.top then declare freshRealm (key s.id) false else some freshRealm

def compile (s : Site) (caller directive : Bool) (n : Nat) : Option Report := do
  let g ← prepare s
  match construct (s.caller caller) (assignment directive n) with
  | .error .syntaxError => do
    guard s.expectsSyntax
    pure {global := g, completion := .undef, caught := some .syntaxError, guards := 1}
  | .error _ => none
  | .ok f => do
    let result ← launch s caller g f
    guard (!s.expectsSyntax)
    pure result

theorem independent (s : Site) (caller other directive : Bool) (n : Nat) :
    construct (s.caller caller) (assignment directive n) =
    construct (s.caller other) (assignment directive n) := by
  cases directive <;> rfl

theorem error_iff {s caller directive n} :
    construct (Site.caller s caller) (assignment directive n) = .error .syntaxError ↔
      directive = true := by
  cases directive <;> constructor <;> intro h
  · cases h
  · cases h
  · rfl
  · rfl

theorem executed {caller directive n f} (g : Object) {old enumerable configurable}
    (ok : construct caller (assignment directive n) = .ok f)
    (had : g.own (key "eval") = some (.data old true enumerable configurable)) :
    directive = false ∧ f.metadata = callable "anonymous" ∧
      ∃ t, invoke f.body.statement g = some (.ok .undef,t) ∧
        t.global.own (key "eval") = some (.data (num n) true enumerable configurable) ∧
        t.arguments = some mapped := by
  obtain ⟨d,rfl⟩ := construct_iff.mp ok
  exact ⟨d,rfl,call_eval had n⟩

end JsProof.Test262.OrdinaryDynamic
