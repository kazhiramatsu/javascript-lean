import JModelIteratorAbruptRun
import JModelSeries

/-!
The same parsed input, initial realm and exact final heap witness the original observation and the executable check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
theorem setup_checked :
    Ends (setup p) realm i t ↔ IteratorClosure.prepare home (IteratorProxyValue.field p) =
      some (i,t) := by
  rw [setup_iff]
  refine ⟨?_,IteratorClosure.prepared⟩
  rintro ⟨cls,u,proto,obj,z,derived,read,found,made,written⟩
  rw [IteratorClosure.prepare,IteratorShape.derived_iff.mpr derived]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [IteratorConsumerVM.static_prototype.mp read]
  dsimp only [Option.bind_some]
  rw [found]
  dsimp only [Option.bind_some]
  rw [made]
  dsimp only [Option.bind_some]
  rw [written]
  rfl

def Plan (p : IteratorProxyValue.Program) :=
  ∃ i h t, Ends (setup p) realm i h ∧ Run p i h t

theorem original_iff : IteratorProxyValue.Verified p ↔ Plan p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr setup_iff.symm run_iff.symm

theorem check_iff : Plan p ↔ IteratorProxyValue.check p = true := by
  refine ⟨?_,fun ok => original_iff.mp (IteratorProxyValue.verified ok)⟩
  rintro ⟨i,h,t,ready,ran⟩
  rw [IteratorProxyValue.check,IteratorProxyValue.execute,setup_checked.mp ready]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [run_checked.mp ran]
  rfl

theorem only_value (ok : Plan p) :
    valueKey = .string p.spec.key ∧ Properties.truthy (.primitive p.spec.fallback) = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,failed,_⟩ := ok
  have at_site := occurrence failed
  exact ⟨at_site.2.2.1,at_site.2.2.2.2.1⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorProxyValue.Pass strict src ↔
      Accepted sys w IteratorProxyValue.lexAll IteratorProxyValue.parse strict src Plan :=
  Series.file fun _ => original_iff

end JsProof.JSCert.Registered.IteratorValueFailure
