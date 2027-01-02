import JModelConstructQuery

/-!
A caught conversion error retains a preceding binding update. Even
with an arbitrary host policy, a throw during operand preparation
prevents parsing and the catch can inspect the new binding.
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

variable {prior : Item} {value result err : Scalar} {mode : Form}

def failing (mode : Form) (x : String) (value result err : Scalar) : Builder :=
  ⟨mode,[⟨.constant (.custom (.set x value result)),[]⟩,⟨.constant (.custom (.raise err)),[]⟩]⟩

def changed (s : Trace) (x : String) (value result err : Scalar) : Trace :=
  ⟨(x,.primitive value)::s.bindings,.raise err::.set x value result::s.calls⟩

theorem write_throw (present : s.bindings.lookup x = some prior)
    (small : ∃ text, result.print = some text) :
    Runs machine (prepare (failing mode x value result err).args) s (.abrupt err)
      (changed s x value result err) := by
  obtain ⟨str,print⟩ := small
  have one : toText s (.custom (.set x value result)) = some (.ok str,
      ⟨(x,.primitive value)::s.bindings,.set x value result::s.calls⟩) := by
    rw [toText]
    refine Objects.Assign.bind_some_iff.mpr
      ⟨(.ok result,⟨(x,.primitive value)::s.bindings,.set x value result::s.calls⟩),?_,?_⟩
    · rw [toPrimitive,applyMethod]
      dsimp only [write]
      rw [present]
      rfl
    · exact Objects.Assign.bind_some_iff.mpr ⟨_,print,rfl⟩
  apply prepared.mpr
  have evalBoth : Ordered argument s (failing mode x value result err).args
      (.ok [.custom (.set x value result),.custom (.raise err)],s) :=
    Objects.DynamicFunction.visit_iff.mp rfl
  refine Prepared.coercion evalBoth ?_
  apply Objects.DynamicFunction.visit_iff.mp
  rw [Objects.DynamicFunction.visit,one]
  rfl

theorem caught (present : s.bindings.lookup x = some prior)
    (small : ∃ text, result.print = some text) (host : Host) :
    Runs machine ((construct host (failing mode x value result err)).bind fun r =>
      query r (.assigned x value)) s () (changed s x value result err) := by
  apply Runs.bind_iff.mpr
  refine ⟨_,_,throw_before_policy (write_throw present small) host,query_iff.mpr (.assigned ?_)⟩
  rw [readBinding,changed]
  dsimp only
  rw [List.lookup_cons]
  have same : (x == x) = true := decide_eq_true rfl
  rw [same]
  rfl

theorem only_reads {r : Creation} (no : ∀ f, r ≠ .created f)
    {qs : List DynamicFunction.Query} (ran : Runs machine (series r qs) s () t) :
    s = t ∧ ∀ q ∈ qs, ∃ name value, q = .assigned name value ∧ readBinding s name = some value.value := by
  induction qs generalizing s with
  | nil => exact ⟨Flow.Series.empty.mp ran,fun _ h => nomatch h⟩
  | cons q qs ih =>
    obtain ⟨u,first,more⟩ := Flow.Series.cons.mp ran
    cases query_iff.mp first with
    | constructor eq _ | member eq _ | result eq _ _ => exact False.elim (no _ eq)
    | assigned seen =>
      obtain ⟨same,all⟩ := ih more
      refine ⟨same,?_⟩
      intro later member
      cases member with
      | head => exact ⟨_,_,rfl,seen⟩
      | tail _ next => exact all _ next

end JsProof.JSCert.Registered.FunctionMaker
