import JModelConstructBody
import FlowSeries

/-!
After construction, assertions read the current bindings. A member or
constructor check uses the installed prototype. A call evaluates the
actual arguments again and carries its precise post-state onward.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

variable {q : DynamicFunction.Query} {xs ys qs : List DynamicFunction.Query}
  {want : Expect}

def checkResult (f : DynamicFunction.Code) (args : List Argument) (want : Expect) :
    Flow.Linear.Code Trace Unit :=
  (call f args).bind fun
  | .ok v => insist (observed want v) (.done ())
  | .abrupt _ => .blocked "the generated function threw during a result assertion"

theorem result_iff :
    Runs machine (checkResult f args want) s () t ↔
      ∃ out, Called f s args out t ∧ observed want out = true := by
  rw [checkResult,Runs.bind_iff]
  constructor
  · rintro ⟨status,_,invoked,rest⟩
    cases status with
    | abrupt => cases rest
    | ok v =>
      obtain ⟨yes,done⟩ := insisting.mp rest
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
      exact ⟨v,called.mp invoked,yes⟩
  · rintro ⟨_,ran,ok⟩
    exact ⟨_,_,called.mpr ran,insisting.mpr ⟨ok,.done⟩⟩

def query (r : Creation) : DynamicFunction.Query → Flow.Linear.Code Trace Unit
  | .assigned x v => .read fun h => Flow.Linear.require (readBinding h x = some v.value) (.done ())
  | .constructor => match r with
    | .created f => fetch (constructor f) fun _ => .done ()
    | _ => .blocked "constructor access requires a created function"
  | .member => match r with
    | .created f => match member f with
      | some (.normal true,_) => .done ()
      | _ => .blocked "the generated function must be an instance of Function"
    | _ => .blocked "instance check requires a created function"
  | .result args want => match r with
    | .created f => checkResult f args want
    | _ => .blocked "result assertion requires a created function"

theorem query_iff : Runs machine (query r q) s () t ↔ Valid r s q t := by
  constructor
  · intro run
    cases q with
    | assigned =>
      rw [query,Runs.read_iff,Flow.Linear.require_iff] at run
      obtain ⟨ok,done⟩ := run
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
      exact .assigned ok
    | constructor =>
      cases r with
      | created f =>
        rw [query,constructor_lookup,fetch,Runs.done_iff] at run
        cases run.2
        exact .constructor rfl (constructor_lookup f)
      | _ => cases run
    | member =>
      cases r with
      | created f =>
        rw [query,member_result] at run
        cases (Runs.done_iff.mp run).2
        exact .member rfl (in_realm f)
      | _ => cases run
    | result =>
      cases r with
      | created =>
        obtain ⟨_,ran,ok⟩ := result_iff.mp run
        exact .result rfl ran ok
      | _ => cases run
  · intro ok
    cases ok with
    | assigned seen => exact .read (Flow.Linear.require_iff.mpr ⟨seen,.done⟩)
    | constructor eq _ => cases eq; exact .done
    | member eq _ => cases eq; exact .done
    | result eq ran expected => cases eq; exact result_iff.mpr ⟨_,ran,expected⟩

abbrev series (r : Creation) := Flow.Series.compile (query r)

theorem sequence : Runs machine (series r qs) s () t ↔ DynamicFunction.Sequence r s qs t := by
  induction qs generalizing s with
  | nil =>
    rw [series,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun run => by cases run; rfl⟩
  | cons q qs ih =>
    rw [series,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next (query_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | next first rest => exact ⟨_,query_iff.mpr first,ih.mpr rest⟩

end JsProof.JSCert.Registered.FunctionMaker
