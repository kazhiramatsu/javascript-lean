import JModelIteratorInputsForward
import JModelIteratorFactoryDirect

/-!
A bare factory call yields its bound function without invoking it. An exception assertion also invokes that exact function with no new arguments and checks its completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
open Test262.IteratorBinding (receiver Factory)
open IteratorInputVM (forward)

def Finish (a : Apply) (b : Bound) (u : IteratorApply.Env) (z : IteratorApply.Env) :
    Option Bool → Prop
  | none => z = {u with heap := b.heap}
  | some wanted => ∃ t, Reject (forward a.method b.binding []) b.heap wanted t ∧
      z = {u with heap := t}

def Run (fixed : Bool) (s : IteratorApply.Env) (a : Apply) (short : Bool) (x : Atom)
    (ex : Option Bool) (z : IteratorApply.Env) :=
  ∃ v u b, Ends (value x) s v u ∧ Wrap fixed u.heap a v short b ∧ Finish a b u z ex

theorem projected (ok : Run true s a short x ex z) : Run false s a short x ex z := by
  obtain ⟨v,u,b,eval,made,last⟩ := ok
  exact ⟨v,u,b,eval,weaken made,last⟩

theorem form (made : Wrap exactSlot h a v short b) :
    ∃ arg, IteratorLazy.argument a.arg = some arg ∧
      b.binding = ⟨a.method.id,(receiver h v short).1,[arg]⟩ := by
  obtain ⟨_,self,t,arg,init,got,_,_,tag⟩ := made
  rw [owner_iff.mp init]
  exact ⟨arg,load_iff.mp got,tag⟩

theorem invoked (made : Wrap exactSlot u.heap a v short b) :
    Finish a b u z (some wanted) ↔
      ∃ arg out, IteratorLazy.argument a.arg = some arg ∧
        IteratorInputs.Dispatched context 4 a.method b.heap (receiver u.heap v short).1 arg
          none out ∧ out.1 = .typeError ∧ (data out.2).invalid = false ∧ wanted = true ∧
          z = {u with heap := out.2} := by
  obtain ⟨arg,got,tag⟩ := form made
  constructor
  · rintro ⟨t,⟨ran,clean,yes⟩,last⟩
    rw [tag] at ran
    exact ⟨arg,(.typeError,t),got,dispatch_iff.mp ran,rfl,clean,yes,last⟩
  · rintro ⟨other,⟨exit,t⟩,same,ran,result,clean,yes,last⟩
    cases Option.some.inj (same.symm.trans got)
    cases result
    refine ⟨t,⟨?_,clean,yes⟩,last⟩
    rw [tag]
    exact dispatch_iff.mpr ran

theorem run_iff :
    Run false s a short x ex z ↔ Factory s a short x ex z := by
  constructor
  · rintro ⟨v,u,b,got,made,last⟩
    refine ⟨v,u,b,value_iff.mp got,wrap_iff.mp made,?_⟩
    cases ex with
    | none => exact last
    | some => exact (invoked made).mp last
  · rintro ⟨v,u,b,got,made,last⟩
    have bound := wrap_iff.mpr made
    refine ⟨v,u,b,value_iff.mpr got,bound,?_⟩
    cases ex with
    | none => exact last
    | some => exact (invoked bound).mpr last

end JsProof.JSCert.Registered.IteratorFactories
