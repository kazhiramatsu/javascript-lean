import ObjectLiteralMatrixProgram
import ObjectStringDispatchLaws

/-! The replaceAll gate. IsRegExp reads @@match and applies ToBoolean.
An unexpected call to the sentinel has no success path. The two native
cases have different constructor homes. Their flag accessors read the
original receiver and neither case invokes a matching method. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralProtocol
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCursor (heap)
open LiteralMatrix (Source)
open Strings.Protocol (Input Edition)

inductive Home where
  | localRealm | foreignRealm
  deriving DecidableEq, Repr, Lean.ToExpr

def text (t : Text) := Value.primitive (.text t)

def symbols : Protocol.Hook → SymbolId
  | .replace => 0
  | .matching => 2
  | .matchAll => 3
  | .search => 4
  | .split => 5

def matching := Key.symbol (symbols .matching)
def replacing := Key.symbol (symbols .replace)

variable {S : Type}

def query (call : Calls S) (h : Heap S) (i : ObjectId) :=
  RegExpFlags.access call 4 3 h i

def isRegExp (call : Calls S) (brand : ObjectId → Bool) (h : Heap S) :
    Value → Option (Outcome S Bool)
  | .object i => do
    let answer ← query call h i matching
    answer.bind fun v t =>
      some (.normal (if v = .undef then brand i else Properties.truthy v),t)
  | _ => some (.normal false,h)

def gated (call : Calls S) (brand : ObjectId → Bool) : Protocol.Ops S :=
  { strings := {(LiteralCursor.base (S := S)).strings with
      conversion := {(LiteralCursor.base (S := S)).strings.conversion with
        get := query call,callable := fun _ v => decide (v = .object 16)}
      isRegExp := isRegExp call brand}
    symbol := symbols
    primitiveGet := fun _ _ _ => none }

def borrowed (receiver : Value) : Input := ⟨.replaceAll,receiver,.undef,.undef⟩
def attempt : Input := ⟨.replaceAll,text [],.object 0,text []⟩

def home (origin : Home) : Heap Home :=
  let holder := LiteralCursor.proto.put matching (.data (.object 16) true false true)
  ⟨LiteralCursor.slot (some 1) 0 :: holder :: LiteralCursor.realm.tail ++
    [LiteralCursor.function],origin⟩

def noFlags : RegExpFlags.Slots := fun i => if i = 0 then some [] else none
def getter : Calls Home := fun fn receiver _ h =>
  match LiteralCursor.getters.find? (fun g => decide (g.2 = fn)) with
  | some g => (RegExpFlags.has 1 noFlags g.1 receiver,h)
  | none => (.typeError,h)

def guardNative := gated getter (fun i => (noFlags i).isSome)

def fake (flags : Value) : Heap Unit :=
  ⟨[{prototype := some 1,
     properties := [(matching,.fresh (.object 16)),(Protocol.flags,.fresh flags)]}] ++
    List.replicate 15 ({} : Object) ++ [LiteralCursor.function],()⟩

def guardFake := gated LiteralMatrix.getter (fun _ => false)

def rejected (ops : Protocol.Ops S) (a : Input) (h : Heap S) :=
  Protocol.Executed .es2025 ops a h (.typeError,h)

theorem null_receiver (ops : Protocol.Ops S) (h : Heap S) :
    rejected ops (borrowed (.primitive .null)) h := rfl

theorem missing_receiver (ops : Protocol.Ops S) (h : Heap S) :
    rejected ops (borrowed .undef) h := rfl

theorem native_flags (origin : Home) :
    RegExpFlags.Accessed getter 4 3 (home origin) 0 Protocol.flags
      (.normal (text []),home origin) :=
  RegExpFlags.access_iff.mp rfl

theorem native_rejected (origin : Home) :
    rejected guardNative attempt (home origin) := Protocol.run_iff.mp rfl

theorem function_truth (flag : Value) :
    isRegExp LiteralMatrix.getter (fun _ => false) (fake flag) (.object 0) =
      some (.normal true,fake flag) := rfl

theorem sentinel_uncalled (s : Heap Unit) (receiver : Value) (args : List Value) :
    guardFake.strings.conversion.call s (.object 16) receiver args = none := rfl

theorem empty_flags : rejected guardFake attempt (fake (text [])) := Protocol.run_iff.mp rfl
theorem absent_flags : rejected guardFake attempt (fake .undef) := Protocol.run_iff.mp rfl
theorem null_flags : rejected guardFake attempt (fake (.primitive .null)) := Protocol.run_iff.mp rfl

end JsProof.Objects.LiteralProtocol
