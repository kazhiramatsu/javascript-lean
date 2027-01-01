import FlowClassBorrowRead
import Test262SymbolRealm

/-! Read the Symbol binding and the requested member on each realm's
    own objects. These two reads work with any accessor dispatcher. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.SymbolRealm.RealmFlow
open Objects Symbols
open BigIntMethod (Origin Visits)
open PrimitiveHome (key address)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine)

abbrev Code := Flow.Linear.Code (Heap Unit)

def get (call : Calls Unit) (i : ObjectId) (name : String) : Code Objects.Value :=
  (Flow.OrdinaryAccess.get (fire call) i (key name) (.object i) 1).bind fun
  | .normal v => .done v
  | _ => .blocked "the intrinsic read must complete normally"

theorem get_iff {call i name s v t} :
    Flow.Runs machine (get call i name) s v t ↔
      Get call s i (key name) (.object i) 1 (.normal v,t) := by
  rw [get,Flow.Runs.bind_iff,Objects.get_iff,← Flow.OrdinaryAccess.get_iff (dispatches call)]
  constructor
  · rintro ⟨status,u,seen,done⟩
    cases status with
    | normal => cases done; exact seen
    | _ => cases done
  · exact fun seen => ⟨_,_,seen,.done⟩

def global (r : Origin) (call : Calls Unit) := get call (address r .global) "Symbol"

theorem global_effect (r call) :
    effect (global r call) world = some (.object (address r .symbol),world) :=
  Flow.Linear.runs_iff.mp (get_iff.mpr (binding r call))

def member (r : Origin) (call : Calls Unit) (m : Member) : Code Objects.Value :=
  (global r call).bind fun
  | .object i =>
    match m with
    | .ctor => .done (.object i)
    | .method fn => get call i fn.name
    | .constant c => get call i c.name
  | _ => .blocked "Symbol constructor is not an object"

theorem member_effect (r call m) : effect (member r call m) world = some (m.value r,world) := by
  rw [member.eq_def,sequence,global_effect]
  cases m with
  | ctor => rfl
  | method fn => exact Flow.Linear.runs_iff.mp (get_iff.mpr (read_method r fn call))
  | constant c => exact Flow.Linear.runs_iff.mp (get_iff.mpr (read_constant r c call))

theorem member_trace {r call m v t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (member r call m) world)
      (Flow.VM.start (.done v) t) ↔ v = m.value r ∧ t = world := by
  rw [Flow.Linear.trace_iff,member_effect]
  constructor
  · intro ok; cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

end JsProof.Test262.SymbolRealm.RealmFlow
