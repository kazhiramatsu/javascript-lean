import Test262FunctionNameFor
import ObjectGlobalBinding
import ObjectCompoundEnv
import Test262FunctionMetadataFacts

/-! Project onto the single binding or reference under observation.
A write to a named expression's inner self cell in non-strict code
leaves that cell unchanged, but the *value* of the assignment still
feeds the outer mutable binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open TopLevel (Env varProperty)
open AsyncNamedScope (Environment get assign named)

def globalKey := key "globalVar"
def emptyGlobal : Env := ⟨{},[]⟩
def global (v : V) : Env := ⟨{properties := [(globalKey,varProperty v)]},[]⟩

theorem declared :
    emptyGlobal.declare (.script false) globalKey .variable = some (global .undef) := rfl

def Changed (old rhs : V) :=
  (global old).assign (.script false) globalKey rhs = some (global rhs) ∧
  (global rhs).read (.script false) globalKey = some rhs

theorem changed (old rhs : V) : Changed old rhs := ⟨rfl,rfl⟩

def writable (v : V) (rest : Environment V) : Environment V :=
  some ⟨v,true,false⟩::rest

def Bound (value : V) :=
  ∀ rest : Environment V,
    AsyncNamedScope.assign false value (writable .undef rest) =
      some (.changed,writable value rest) ∧
    AsyncNamedScope.get (writable value rest) = some value

theorem bound (value : V) : Bound value :=
  fun _ => ⟨rfl,rfl⟩

def Dual (self rhs : V) :=
  ∀ outside : Environment V,
    AsyncNamedScope.assign false rhs (named .direct self outside) =
      some (.ignored,named .direct self outside) ∧
    AsyncNamedScope.get (named .direct self outside) = some self ∧ Bound rhs

theorem inner (self rhs : V) : Dual self rhs :=
  fun outside => ⟨AsyncNamedScope.immutable false .direct self rhs outside,
    AsyncNamedScope.get_name .direct self outside,bound rhs⟩

theorem strict_failure (self rhs : V) (outside : Environment V) :
    AsyncNamedScope.assign true rhs (named .direct self outside) =
      some (.typeError,named .direct self outside) :=
  AsyncNamedScope.immutable true .direct self rhs outside

def Scoped (value : V) :=
  ∀ old : V, ∀ rest : Environment V,
    AsyncNamedScope.get (writable value (writable old rest)) = some value ∧
    AsyncNamedScope.get (writable old rest) = some old ∧
    AsyncNamedScope.assign false value (none::writable old rest) =
      some (.changed,none::writable value rest) ∧
    AsyncNamedScope.get (none::writable value rest) = some value

theorem shadow (value : V) : Scoped value :=
  fun _ _ => ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.FunctionNameAssignment
