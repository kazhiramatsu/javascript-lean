import Test262TypedRABMapSpeciesCalls
import Test262TypedRABSpeciesMachine
import Test262TypedRABSpanEffect

/-!
Validate before entering the species constructor, and resize only
after super has allocated the result of the requested length. Each
read in the subsequent map traversal is related to the resized
source bytes. Result reconstruction uses the actual typed-array codec.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABMapSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorResizeCallback (atIndex concrete normalize emitted)
open IteratorStable (Rule Writes empty)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Invocation Trail Event)
open TypedSpecies (resultId)
open TypedRABCallback (value Stored stored)
open TypedRABSpecies (forwarded Forwarded)

def Scenario.check (r : Scenario) :=
  decide (r.size ≤ 8) && evaluate r false && evaluate r true

structure Executed (r : Scenario) (e : Element) (le : Bool)
    (b t : Block) (out : Trail State) : Prop where
  writes : Writes e le .linear 0 r.writes (empty 4) (extent e 4 zeros) b
  bytes : Image e le r.before b
  aligned : (r.view.view e).offset % e.bytes = 0 ∧ (r.view.view e).Fits (4*e.bytes)
  live : (r.view.record e b).length = some 4
  validated : TypedRABCallback.validated (r.view.record e b) = .normal (r.view.record e b)
  size : TypedRABSpan.capacity r.size e
  constructing : ∀ d, Forwarded r.view e b t 4 (r.size*e.bytes) d
  post : Image e le r.after t
  traversal : Execution r (format e).big out
  accessed : ∀ i, load r (format e).big i = (concrete r.view e le t i).getD .undef
  observed : out.events = (List.range 4).map (Record r e le t)
  casts : ∀ d i, collect (shape e d) (load r (format e).big i) =
    normalize (load r (format e).big i)
  typed : ∀ d, response (shape e d) = some (emitted (format e).big 0)
  stored : Stored e le 4 out.heap.extra.out.reverse
  byteLength : t.size = r.size*e.bytes

def Run (r : Scenario) (le : Bool) (e : Element) := ∃ b t out, Executed r e le b t out

theorem execute {r : Scenario} (ok : r.check = true) (le : Bool) (e : Element) :
    Run r le e := by
  obtain ⟨x,big⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,numeric⟩ := Bool.and_eq_true_iff.mp x
  have small := of_decide_eq_true valid
  have writes : Rule.linear.valid 4 0 r.writes = true := by
    rw [Scenario.writes]
    cases r.write <;> kernel_rfl
  obtain ⟨b,log,image⟩ := IteratorStable.rewrite_cells (r:=.linear)
    (IteratorStable.empty_image e le (by decide : 4 ≤ 8)) (i:=0) (n:=r.writes) writes
  have before : Image e le r.before b := image
  have aligned := IteratorResize.construct (r:=r.view) (n:=4) (by
    rw [Scenario.view,IteratorSearch.view];cases r.fixed <;> decide) e
  have len : (r.view.record e b).length = some 4 := by
    rw [IteratorResize.measured before,Scenario.view,IteratorSearch.view,Scenario.before,
      Scenario.writes]
    cases r.write <;> cases r.fixed <;> rfl
  obtain ⟨t,changed,post⟩ := before.change small
  have ok : evaluate r (format e).big = true := by cases (format e).big;exact numeric;exact big
  obtain ⟨z,ran⟩ := evaluated ok
  refine ⟨b,t,z,log,before,aligned,len,TypedSpeciesDefault.valid_result len,
    TypedRABSpan.indexed small _,fun d => forwarded _ _ _ d changed,post,ran,
    seen post,actual post ran,fun _ i => normalized _ _ _ i,zero e,?_,post.size⟩
  rw [ran.destination]
  exact TypedRABCallback.stored le
    (by cases (format e).big <;> kernel_rfl)
    (by rw [List.length_replicate])
end JsProof.Test262.TypedRABMapSpecies
