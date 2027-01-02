import JModelIteratorDenseMethods
import JModelIteratorFactoryLoop

/-!
Relate both method lookup policies to the same parsed tests. The stronger plan gives the old trace action by action, preserving all within-action boundaries.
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
open Test262.IteratorBinding (Mode Test Executed home)
variable {mode : Mode} {q : Test} {qs : List Test} {ms : List Apply}
  {p : Test262.IteratorBinding.Program}
def Plan (fixed : Bool) (p : Test262.IteratorBinding.Program) :=
  ∃ h, Ends (IteratorDense.methods p.actions) home () h ∧
    Series.Inspect (Action fixed p) h p.actions

theorem original_iff : Test262.IteratorBinding.Verified p ↔ Plan false p :=
  exists_congr fun _ => and_congr IteratorDense.methods_iff.symm looped

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    Test262.IteratorBinding.Pass strict src ↔
      Accepted sys w Test262.IteratorBinding.lexAll Test262.IteratorBinding.parse strict src
        (Plan false) :=
  Series.file fun _ => original_iff

theorem check_iff : Plan true p ↔ Test262.IteratorBinding.check p = true := by
  constructor
  · rintro ⟨h,made,ran⟩
    rw [Test262.IteratorBinding.check,IteratorDense.methods_checked.mp made]
    exact loop_checked.mp ran
  · intro ok
    rw [Test262.IteratorBinding.check] at ok
    cases hit : IteratorLazy.methods home p.actions with
    | none => rw [hit] at ok; cases ok
    | some t =>
      rw [hit] at ok
      exact ⟨t,IteratorDense.methods_checked.mpr hit,loop_checked.mpr ok⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  obtain ⟨h,made,ran⟩ := ok
  refine ⟨h,made,Series.inspect_each.mpr ?_⟩
  intro a member
  obtain ⟨z,path⟩ := Series.inspect_each.mp ran a member
  exact ⟨z,same_history path⟩

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith Test262.IteratorBinding.lexAll strict src ts ∧
    Test262.IteratorBinding.parse ts = some p ∧ Plan true p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    Test262.IteratorBinding.Pass strict src := by
  obtain ⟨ts,p,lex,parse,ran⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mpr (conservative ran)⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : Test262.IteratorBinding.lexAll body = .ok ts)
    (parsed : Test262.IteratorBinding.parse ts = some p)
    (accepted : Test262.IteratorBinding.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith Test262.IteratorBinding.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorFactories
