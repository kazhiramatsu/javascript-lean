import Test262ArrayJoinGrowth
import FlowTypedJoinGrowthResize
import FlowTypedStorageGetter

/-!
A borrowed Array join on a typed view gets the inherited length once.
Only numeric keys may see the updated backing store. The separator
runs on a disjoint conversion heap with an observable call counter.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BorrowedJoin
open Objects Test262
open Values (Text)
open TypedArrays (Witness)
open ArrayJoinGrowth (ops lengthValue layout)
open TypedJoinDetachComposition (hooks dispatches callable)
open TypedJoinDetach (source initial changed)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.Effect (Implements)
open Flow.JoinSchedule (Models prepare prepare_iff)
open DataViewFlow (Trace)
variable {w : Witness} {a : Snapshot} {sep : Text} {n : Nat}

def atKey (w : Witness) (a : Snapshot) (i : ObjectId) (k : Key) :
    Code (Heap Nat) (Objects.Completion Objects.Value) :=
  if k = Assign.lengthKey then .read fun h =>
    if i = w.id ∧ h.extra = 0 then .done (.normal (lengthValue w))
    else .blocked "length queried after separator conversion or on another receiver"
  else (TypedJoinComposition.indexed a).get i k

def toInteger : Objects.Value → Code (Heap Nat) (Objects.Completion ArraySearch.Offset)
  | .primitive (.number x) => .done (.normal (ArraySearch.truncate x))
  | _ => .blocked "expected a number from the length getter"

def methods (w : Witness) (a : Snapshot) (s : Text) : Flow.JoinSchedule.Methods Nat Empty Empty :=
  let original := hooks s a
  ⟨{original.base with get := atKey w a, convert := toInteger},original.text⟩

theorem at_key (i : ObjectId) (k : Key) :
    Implements machine (atKey w a i k) (fun h => (ops w a sep).base.get h i k) := by
  intro h answer t
  dsimp only [ops,atKey]
  by_cases len : k = Assign.lengthKey
  · rw [ite_eq_left len,ite_eq_left len,Flow.Runs.read_iff]
    by_cases ok : i = w.id ∧ h.extra = 0
    · rw [ite_eq_left ok,ite_eq_left ok]
      exact Implements.done _
    · rw [ite_eq_right ok,ite_eq_right ok]
      exact Implements.blocked _
  · rw [ite_eq_right len,ite_eq_right len]
    exact (TypedJoinComposition.indexed_iff a).get i k

theorem models (w : Witness) (a : Snapshot) (s : Text) :
    Models machine (methods w a s) (ops w a s) := by
  have typed := TypedJoinComposition.models (dispatches s) callable a
  refine ⟨⟨typed.base.box,fun i k => at_key i k,typed.base.has,?_⟩,typed.text⟩
  intro v
  cases v with
  | object | symbol => exact Implements.blocked _
  | primitive x => cases x <;> first | exact Implements.blocked _ | exact Implements.done _

def capture (w : Witness) (a : Snapshot) (s : Text) :=
  prepare (methods w a s) (.object w.id) source

theorem capture_effect (w : Witness) (a : Snapshot) (sep : Text) (h : Heap Nat) :
    effect (capture w a sep) h = ArrayJoin.prepare (ops w a sep) h (.object w.id) source :=
  Flow.Linear.effect_of_implements (prepare_iff (models w a sep) _ _) _

theorem independent (w : Witness) (a b : Snapshot) (sep : Text) (h : Heap Nat) :
    effect (capture w a sep) h = effect (capture w b sep) h := by
  rw [capture_effect,capture_effect,ArrayJoin.prepare,ArrayJoin.prepare]
  have same : ∀ y i, ArrayJoin.measure (ops w a sep) y i = ArrayJoin.measure (ops w b sep) y i := by
    intro y i
    dsimp only [ArrayJoin.measure,ops]
    rw [ite_eq_left rfl,ite_eq_left rfl]
  change (some (Objects.Completion.normal w.id,h)).bind _ = (some (Objects.Completion.normal w.id,h)).bind _
  dsimp only [Option.bind,Outcome.bind]
  rw [same]
  rfl

def Captured (w : Witness) (a : Snapshot) (s : Text) (n : Nat) :=
  TypedStorage.Returned (layout w) w.capacity .length (TypedArrayBrands.number n) ∧
  Trace (capture w a s) initial (.normal ⟨w.id,n,s⟩) changed

theorem captured_iff : Captured w a sep n ↔
    TypedGetter.Returned (layout w) w.capacity .length (TypedArrayBrands.number n) ∧
    ArrayJoin.prepare (ops w a sep) initial (.object w.id) source =
      some (.normal ⟨w.id,n,sep⟩,changed) := by
  rw [Captured,TypedStorage.returned_iff,Trace,Flow.Linear.trace_iff,capture_effect]

theorem once (ok : Captured w a sep n) (b : Snapshot) (i : ObjectId) :
    Captured w b sep n ∧ effect (atKey w b i Assign.lengthKey) changed = none := by
  refine ⟨⟨ok.1,?_⟩,?_⟩
  · rw [Trace,Flow.Linear.trace_iff,independent w b a]
    exact Flow.Linear.trace_iff.mp ok.2
  · rw [atKey,ite_eq_left rfl,effect,ite_eq_right]
    · rfl
    · intro no
      cases no.2

end JsProof.JSCert.Registered.BorrowedJoin
