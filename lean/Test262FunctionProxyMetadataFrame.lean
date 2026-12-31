import Test262FunctionProxyMetadataProjection

/-! GetPrototypeOf forwards after finding an absent trap. The target and handler from the live proxy are preserved while resolving both later methods. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

open Proxies.Forward

def protoLookup : Lookup (List Event) := fun h owner =>
  ordinaryLookup noCall eligible (key "getPrototypeOf") (record h .proto) owner
def direct : Proxies.Direct (List Event) (Option ObjectId) := fun h i => do
  return (.normal (← h.node i).prototype,h)
def noProtoTrap : Proxies.Trapped (List Event) (Option ObjectId) :=
  fun _ _ _ _ => none

def prototype := through proxies protoLookup direct noProtoTrap 2

theorem from_target :
    Dispatched proxies protoLookup direct noProtoTrap 2 world 10
      (.normal (some 1),record world .proto) :=
  through_iff.mp (by rfl')

def choose (h : History) (handler : Nat) : Proxies.Method → Outcome (List Event) (Option ObjectId)
  | .own => (ordinaryLookup noCall eligible (key "getOwnPropertyDescriptor") h handler).getD
      (.typeError,h)
  | .read => (ordinaryLookup noCall eligible (key "get") h handler).getD (.typeError,h)
  | _ => (.typeError,h)

def conversion : Objects.Properties.Hooks (List Event) := ⟨noCall,eligible⟩
def convert (h : History) (i : ObjectId) : Outcome (List Event) Descriptor :=
  match Objects.Properties.toDescriptor conversion h 4 (.object i) with
  | some (.normal fields,t) => (.normal fields.complete,t)
  | some (.throwValue v,t) => (.throwValue v,t)
  | some (.typeError,t) => (.typeError,t)
  | none => (.typeError,h)

end JsProof.Test262.FunctionProxyMetadata
