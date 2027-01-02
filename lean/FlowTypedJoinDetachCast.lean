import FlowTypedJoinHooks
import Test262TypedJoinDetach

/-! Separator conversion increments its own counter exactly once.
The fixed witness controls loop length while typed element reads use
the post-conversion memory image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinDetachComposition
open TypedJoinDetach
open TypedJoinComposition (schedule models joined)
open TypedTransferPlans (methods methods_ok)
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text} {sep result : Text} {h t : Heap Nat}

def dispatch (s : Text) : Dispatcher Nat Empty Empty := fun fn self args =>
  if fn = 2 ∧ self = source ∧ args = [] then .read fun h =>
    .write {h with extra:=h.extra+1} (.done (.normal (.primitive (.text s))))
  else .done .typeError

theorem dispatches (s : Text) : Dispatches machine (dispatch s) (invoke s) := by
  intro fn self args h v t
  rw [Flow.Linear.runs_iff]
  unfold dispatch invoke
  dsimp only
  by_cases ok : fn = 2 ∧ self = source ∧ args = []
  · rw [ite_eq_left ok,ite_eq_left ok]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

def callable (v : V) := decide (v = .object 2)

def primitive (s : Text) :=
  Flow.Coercion.run (methods (dispatch s) callable) Symbols.Constant.toPrimitive.id
    (some .string) source

theorem primitive_iff {answer : Objects.Completion V} :
    Trace (primitive sep) h answer t ↔ Objects.Conversion.Exotic.Converts
      (coercion sep) Symbols.Constant.toPrimitive.id h (some .string) source (answer,t) := by
  rw [primitive,Trace,Flow.VM.execution_iff,Flow.Coercion.run_iff (ops:=coercion sep)
    (methods_ok (dispatches sep) callable),Objects.Conversion.Exotic.run_iff]

def hooks (s : Text) (a : Snapshot) := schedule (dispatch s) callable (invoke s) a

def execute (s : Text) (w : Witness) (a : Snapshot) :=
  Flow.TypedJoining.invoke (hooks s a) w source

theorem execute_iff :
    Trace (execute sep w a) h out t ↔ Objects.TypedArrays.Join.Joined (ops sep a) w h source (out,t) :=
  joined (dispatches sep) callable

def Finished (w : Witness) (a : Snapshot) (sep result : Text) :=
  w.id = a.record.id ∧ w.view = a.record.view ∧ Trace (execute sep w a) initial (.normal result) changed

theorem finished_iff : Finished w a sep result ↔ Executed w a sep result := by
  rw [Finished,execute_iff]
  exact ⟨fun ⟨i,v,run⟩ => ⟨i,v,run,fun _ other =>
    Objects.TypedArrays.Join.deterministic other run⟩,
    fun ⟨i,v,run,_⟩ => ⟨i,v,run⟩⟩

end JsProof.Test262.TypedJoinDetachComposition
