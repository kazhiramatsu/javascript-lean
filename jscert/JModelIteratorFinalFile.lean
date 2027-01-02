import JModelIteratorFinalLoop
import JModelIteratorDenseMethods

/-!
Lexing and parsing bind the class, methods, finalizer, and event streams to the supplied script. Keep the executable descriptor constraints in addition to the original relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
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
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
variable {bs : List Block} {ms : List Apply}
open IteratorClassFields (declare declare_eq declared)
open IteratorProxyValue (home)

def Plan (fixed : Bool) (p : IteratorRelease.Program) :=
  ∃ c t h, Ends (declare p.spec.finalizer.layout) home c t ∧
    Ends (IteratorDense.methods p.actions) t () h ∧ Series.Inspect (Group fixed p c) h p.blocks

theorem original_iff : IteratorRelease.Verified p ↔ Plan false p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr declared.symm (and_congr IteratorDense.methods_iff.symm loops_iff)

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorRelease.Pass strict src ↔
      Accepted sys w IteratorRelease.lexAll IteratorRelease.parse strict src (Plan false) :=
  Series.file fun _ => original_iff

theorem check_iff : Plan true p ↔ IteratorRelease.check p = true := by
  constructor
  · rintro ⟨c,t,h,init,made,ran⟩
    rw [relation,Flow.Linear.runs_iff,declare_eq] at init
    rw [IteratorRelease.check,init]
    change (IteratorLazy.methods t p.actions).any
      (fun h => IteratorRelease.loops p c h p.blocks) = true
    rw [IteratorDense.methods_checked.mp made]
    exact loops_checked.mp ran
  · intro ok
    rw [IteratorRelease.check] at ok
    cases init : IteratorLazy.declare home p.spec.finalizer.layout with
    | none => rw [init] at ok; cases ok
    | some pair =>
      obtain ⟨c,t⟩ := pair
      rw [init] at ok
      change (IteratorLazy.methods t p.actions).any
        (fun h => IteratorRelease.loops p c h p.blocks) = true at ok
      cases hit : IteratorLazy.methods t p.actions with
      | none => rw [hit] at ok; cases ok
      | some h =>
        rw [hit] at ok
        exact ⟨c,t,h,Flow.Linear.trace_iff.mpr ((declare_eq _ _).trans init),
          IteratorDense.methods_checked.mpr hit,loops_checked.mpr ok⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  obtain ⟨c,t,h,init,made,ran⟩ := ok
  exact ⟨c,t,h,init,made,project_all ran⟩

def Exact (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith IteratorRelease.lexAll strict src ts ∧
    IteratorRelease.parse ts = some p ∧ Plan true p

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorRelease.Pass strict src := by
  obtain ⟨ts,p,lex,parse,ran⟩ := ok
  exact ⟨ts,p,lex,parse,original_iff.mpr (conservative ran)⟩

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : IteratorRelease.lexAll body = .ok ts)
    (parsed : IteratorRelease.parse ts = some p)
    (accepted : IteratorRelease.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorRelease.lexAll joined comment lex strict,parsed,check_iff.mpr accepted⟩

end JsProof.JSCert.Registered.IteratorFinalizers
