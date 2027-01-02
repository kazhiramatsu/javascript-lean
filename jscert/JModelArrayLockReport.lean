import JModelArrayLockVM

/-!
All operations quantify over the caller's extra state and calls.
The descriptor proposal creates a local object, distinct from the
array. Its prepared heap stays intact even on a throwing method.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLockVM
open Objects
open Integrity (close)
open Arrays.Locked (realm actions result)
open Assign (indexKey lengthKey)
open ArrayLengthVM (Run fire dispatched run_iff)
open Test262.ArrayLocked (Proposal descriptorHooks Refused)
variable {S : Type} {o : Object} {n i : Nat}

def Preserved (s : S) (call : Calls S) (o : Object) (n i : Nat)
    (d : Proposal) (m : Properties.Method) : Prop :=
  let h := d.heap s o
  Blocked (close o) n true (indexKey i) d.fields ∧
    Run (define m (descriptorHooks call) 2 (indexKey i) (.object 5) h.nodes.length)
      h (m.result 2 false,h) ∧
    ArrayLengthVM.Read call h 2 lengthKey (.object 2) h.nodes.length
      (.normal (.primitive (.number (.ofNat n))),h) ∧
    h.node 2 = some (close o) ∧ (close o).own (indexKey i) = none

structure Report (S : Type) (o : Object) (n i : Nat) : Prop where
  stopped : ∀ v, Arrays.writeElement (close o) n true (indexKey i) v = (false,close o)
  absent : (close o).own (indexKey i) = none
  lock : ∀ s : S, Run (prevent 2) (realm s o) (.normal true,realm s (close o))
  length : ∀ (s : S) (call : Calls S), let h := realm s (close o)
    ArrayLengthVM.Read call h 2 lengthKey (.object 2) h.nodes.length
      (.normal (.primitive (.number (.ofNat n))),h)
  reflect : ∀ (s : S) (call : Calls S) (v : Objects.Value), let h := realm s (close o)
    ArrayIndexVM.Write call h 2 (indexKey i) v (.object 2) h.nodes.length (.normal false,h)
  assignment : ∀ (s : S) (hooks : Compound.Property.Hooks S) strict v, let h := realm s (close o)
    Run (assign (actions hooks strict i v)) h (result strict v,h)
  property : ∀ (s : S) call d m, Preserved s call o n i d m

theorem report_iff : Report S o n i ↔ Refused S o n i := by
  constructor
  · intro r
    refine ⟨r.stopped,r.absent,fun s => prevent_iff.mp (r.lock s),
      fun s call => ArrayLengthVM.read_iff.mp (r.length s call),
      fun s call v => ArrayIndexVM.write_iff.mp (r.reflect s call v),
      fun s hooks strict v => assign_iff.mp (r.assignment s hooks strict v),?_⟩
    intro s call d m
    obtain ⟨block,attempt,read,rest⟩ := r.property s call d m
    exact ⟨blocked_iff.mp block,define_iff.mp attempt,ArrayLengthVM.read_iff.mp read,rest⟩
  · intro r
    refine ⟨r.stopped,r.absent,fun s => prevent_iff.mpr (r.prevent s),
      fun s call => ArrayLengthVM.read_iff.mpr (r.length s call),
      fun s call v => ArrayIndexVM.write_iff.mpr (r.reflect s call v),
      fun s hooks strict v => assign_iff.mpr (r.assign s hooks strict v),?_⟩
    intro s call d m
    obtain ⟨block,attempt,read,rest⟩ := r.define s call d m
    exact ⟨blocked_iff.mpr block,define_iff.mpr attempt,ArrayLengthVM.read_iff.mpr read,rest⟩

theorem Report.converted (r : Report S o n i) (s : S) (call : Calls S) (d : Proposal) :
    let h := d.heap s o
    Run (Flow.DescriptorEffect.descriptor (descriptorHooks call) (fire call)
       h.nodes.length (.object 5)) h (.normal d.fields,h) ∧
    Run (define .reflect (descriptorHooks call) 2 (indexKey i) (.object 5) h.nodes.length)
      h (.normal (.primitive (.flag false)),h) ∧
    Run (define .object (descriptorHooks call) 2 (indexKey i) (.object 5) h.nodes.length)
      h (.typeError,h) := by
  refine ⟨?_,(r.property s call d .reflect).2.1,(r.property s call d .object).2.1⟩
  rw [run_iff,Flow.Linear.effect_of_implements (Flow.DescriptorEffect.descriptor_iff
    (hooks := descriptorHooks call) (dispatched call) _ _)]
  exact Test262.ArrayLocked.converted s call o d

theorem Report.outcomes (r : Report S o n i) (s : S)
    (hooks : Compound.Property.Hooks S) (v : Objects.Value) :
    let h := realm s (close o)
    ArrayIndexVM.Write hooks.calls h 2 (indexKey i) v (.object 2) h.nodes.length (.normal false,h) ∧
    ∀ strict out, Run (assign (actions hooks strict i v)) h out ↔
      out = (if strict then .typeError else .normal v,h) := by
  refine ⟨r.reflect s hooks.calls v,?_⟩
  intro strict out
  constructor
  · intro ok
    exact ArrayLengthVM.unique ok (r.assignment s hooks strict v)
  · intro eq
    cases eq
    exact r.assignment s hooks strict v

end JsProof.JSCert.Registered.ArrayLockVM
