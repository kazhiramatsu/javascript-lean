import ObjectResourceStack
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

abbrev StackKind := Objects.Resources.Kind

def method (kind : StackKind) (name : String) (arity : Nat) : Method :=
  ⟨[kind.name,"prototype"],name,name,arity⟩

def methods (k : StackKind) : Table :=
  [method k "adopt" 2, method k "defer" 1, method k k.dispose 0,
    method k "move" 0, method k "use" 1]

def constructors : Table :=
  [⟨[],"DisposableStack","DisposableStack",0⟩,
    ⟨[],"AsyncDisposableStack","AsyncDisposableStack",0⟩,
    ⟨[],"SuppressedError","SuppressedError",3⟩]

def table : Table := constructors ++ methods .sync ++ methods .async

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
