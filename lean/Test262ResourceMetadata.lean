import Test262MethodMetadata

/-! ECMAScript 2027 draft §§20.5.8, 27.3 and 27.4. Constructors and
ordinary methods only. The disposed getter and symbol aliases have
distinct descriptor paths. These entries are outside the 2025 table. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceMetadata
open Properties

inductive Kind where
  | sync | async
  deriving Repr, Lean.ToExpr

def Kind.name : Kind → String
  | .sync => "DisposableStack"
  | .async => "AsyncDisposableStack"

def Kind.dispose : Kind → String
  | .sync => "dispose"
  | .async => "disposeAsync"

def Kind.method (kind : Kind) (name : String) (arity : Nat) : Method :=
  ⟨[kind.name,"prototype"],name,name,arity⟩

def Kind.methods (k : Kind) : Table :=
  [k.method "adopt" 2, k.method "defer" 1, k.method k.dispose 0,
    k.method "move" 0, k.method "use" 1]

def constructors : Table :=
  [⟨[],"DisposableStack","DisposableStack",0⟩,
    ⟨[],"AsyncDisposableStack","AsyncDisposableStack",0⟩,
    ⟨[],"SuppressedError","SuppressedError",3⟩]

def table : Table := constructors ++ Kind.sync.methods ++ Kind.async.methods

abbrev Tokens := MethodMetadata.Tokens
abbrev Program := MethodMetadata.Program
abbrev lexAll := MethodMetadata.lexAll
abbrev parse := MethodMetadata.parse

def check := MethodMetadata.check table
def Pass := MethodMetadata.Pass table

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadata.pass bind comment tokens parsed ok strict

end JsProof.Test262.ResourceMetadata
