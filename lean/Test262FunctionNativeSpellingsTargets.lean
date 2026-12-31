import Test262FunctionBuiltinPrototype
import Test262AnnexMethods
import ObjectBoundMetadataRules
import ObjectExoticPrimitive
import Test262SymbolIdentity
import Test262HarnessNativeMatch

/-! NativeFunction subjects. A bound exotic has no [[SourceText]]
and is distinct from both its target and an ordinary built-in. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

inductive Target where
  | anonymous | named
  | array | objectText | decode | sine | blink | split
  | flags | readProto | writeProto
  deriving Repr, DecidableEq, Lean.ToExpr

def targets : List Target :=
  [.anonymous,.named,.array,.objectText,.decode,.sine,.blink,.split,
    .flags,.readProto,.writeProto]

def Target.property : Target → Option Text
  | .anonymous | .named => none
  | .array => some (ascii "Array")
  | .objectText => some (ascii "toString")
  | .decode => some (ascii "decodeURI")
  | .sine => some (ascii "asin")
  | .blink => some (ascii "blink")
  | .split => some (ascii "[Symbol.split]")
  | .flags => some (ascii "flags")
  | .readProto | .writeProto => some (ascii "__proto__")

def Target.accessor : Target → Text
  | .flags | .readProto => ascii "get "
  | .writeProto => ascii "set "
  | _ => []

def Target.initial (t : Target) (includeAccessor : Bool) : Option Text :=
  if includeAccessor then t.property.map (t.accessor ++ ·) else t.property

def Target.subject (t : Target) (includeAccessor : Bool) : Receiver :=
  match t with
  | .anonymous | .named => .obj .bound
  | _ => .obj (.builtin (t.initial includeAccessor))

theorem classified (t : Target) (a : Bool) :
    (t.subject a).callable = true ∧
    stringify (t.subject a) = .native (t.initial a) := by
  cases t <;> cases a <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.FunctionNativeSpellings
