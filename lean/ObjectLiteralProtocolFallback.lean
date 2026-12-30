import ObjectLiteralProtocolDirect
import ObjectStringReplacePath

/-! Primitive search strings have no ordinary or inherited @@replace
method in a pristine realm. Symbol lookup cannot address an exotic
string index. Each replaceAll fallback converts receiver and pattern
before selecting the literal or strict-callable branch. -/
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
open LiteralCallback (methods Body job trace)
open LiteralMatrix (Compared world Row Query)
open Replacement (Dispatched)

variable {S : Type}

def root : Heap Unit := ⟨[{prototype := some 1},{}],()⟩

def symbolLookup (h : Heap S) (v : Value) : Key → Option (Outcome S Value)
  | .symbol sym =>
    match Objects.get LiteralMatrix.getter root 0 (.symbol sym) v 2 with
    | some (.normal value,_) => some (.normal value,h)
    | _ => none
  | .string _ => none

def literal (id : ObjectId) (b : Body) : Protocol.Ops S :=
  ⟨methods id b,symbols,symbolLookup⟩

def all (s q : Text) (v : Value) : Replacement.Request :=
  ⟨.all,text s,text q,v⟩

variable {id : ObjectId} {b : Body} {s q t a : Text} {h : Heap S}

theorem absent (id : ObjectId) (b : Body) (h : Heap S) (s q : Text) (v : Value) :
    Protocol.Executed .es2025 (literal id b) (all s q v).input h (.normal none,h) :=
  Protocol.run_iff.mp rfl

theorem called (input : Text.Representable s) (search : Text.Representable q)
    (run : Functional.Executed (methods id b) .all (job id s q) h (trace h s q a)) :
    Dispatched .es2025 (literal id b) (all s q (.object id)) h (trace h s q a) := by
  refine ⟨h,absent ..,.value (LiteralCursor.string _ _ input)
    (.value (LiteralCursor.string _ _ search) ?_)⟩
  dsimp only [Replacement.Selected,all]
  rw [ite_eq_left (show
    (literal id b).strings.conversion.callable h (.object id) = true from decide_eq_true rfl)]
  exact run

theorem expanded (id : ObjectId) (b : Body) (h : Heap S)
    (input : Text.Representable s) (search : Text.Representable q)
    (key : Text.Representable t) (output : Text.Representable a)
    (run : Replacement.Replaced .all s q t a) :
    Dispatched .es2025 (literal id b) (all s q (text t)) h ⟨.normal a,h,[]⟩ := by
  refine ⟨h,absent ..,.value (LiteralCursor.string _ _ input)
    (.value (LiteralCursor.string _ _ search) ?_)⟩
  dsimp only [Replacement.Selected,all]
  rw [ite_eq_right (show
    ¬(literal id b).strings.conversion.callable h (text t) = true from Bool.noConfusion)]
  exact .value (LiteralCursor.string _ _ key) ⟨a,run,output,rfl⟩

end JsProof.Objects.LiteralProtocol
