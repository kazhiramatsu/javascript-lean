import FlowTypedLocaleMethod

/-! Dispatch at the primitive prototype while preserving the actual
primitive receiver. The second coercion can invoke both ordinary
conversion hooks through the very same dispatcher. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleComposition
open TypedLocale
open TypedSpecies (Input)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V str)
open Values (Text)
variable {p : TypedLocale.Program} {a : Input} {e : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {s : Snapshot} {h t : Memory} {x : Hook}
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.LocaleSchedule (Methods Models typed)
open TypedTransferPlans (coercion methods methods_ok)
open TypedJoinComposition (indexed indexed_iff)
open TypedJoin (strings)
open Objects.TypedArrays.Locale (Ran)

def applyMethod (x : Hook) (v : V) (args : List V) (fn : V) : Reply :=
  if fn = .object idMethod then fire x idMethod v args else .done .typeError

def request (x : Hook) (v : V) (args : List V) : Reply :=
  Flow.Linear.fetch (home v) fun i =>
    .read fun h => next (Flow.OrdinaryAccess.get (fire x) i methodKey v h.nodes.length)
      (applyMethod x v args)

theorem apply_iff (x : Hook) (v : V) (args : List V) (fn : V) :
    Implements machine (applyMethod x v args fn) fun t =>
      if fn = .object idMethod then some (call x idMethod v args t) else some (.typeError,t) := by
  intro s out t
  dsimp only
  rw [applyMethod]
  by_cases yes : fn = .object idMethod
  · rw [ite_eq_left yes,ite_eq_left yes]
    exact dispatches x _ _ _
  · rw [ite_eq_right yes,ite_eq_right yes]
    exact Implements.done _

theorem request_iff (x : Hook) (v : V) (args : List V) :
    Implements machine (request x v args) fun h => dispatch x h v args := by
  intro h out t
  dsimp only
  rw [request,dispatch]
  cases home v with
  | none => exact Implements.blocked _
  | some i =>
    rw [Flow.Linear.fetch,Flow.Runs.read_iff]
    exact chain (Flow.OrdinaryAccess.get_iff (dispatches x) i methodKey v h.nodes.length)
      (apply_iff x v args)

def callable (v : V) :=
  decide (v = .object 1 ∨ v = .object 2 ∨ v = .object idString ∨
    v = .object idFallback ∨ v = .object idUnused)

def schedule (x : Hook) (s : Snapshot) : Methods Effect Empty Empty :=
  ⟨indexed s,request x,Flow.PatternActions.text (methods (fire x) callable)
    (strings (conversion x))⟩

theorem models (x : Hook) (s : Snapshot) : Models machine (schedule x s) (ops x s) :=
  ⟨indexed_iff s,request_iff x,fun v => Flow.PatternActions.text_iff (ops:=strings (conversion x))
    (methods_ok (dispatches x) callable) v⟩

def run (x : Hook) (s : Snapshot) (sep : Text) (args : List V) :=
  typed (schedule x s) s.record sep args

theorem run_iff {sep : Text} {args : List V} {work : Nat} {out : Objects.Completion Text} :
    Trace (run x s sep args) h (out,work) t ↔ Ran (ops x s) s.record h sep args (out,t) work :=
  Flow.LocaleSchedule.trace (models x s)

end JsProof.Test262.TypedLocaleComposition
