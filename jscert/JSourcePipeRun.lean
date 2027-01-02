import JSourcePipeLoad

/-! A call receives exactly the preceding value as its argument, with
no additional arguments. Both the store and the next input are bound
to the actual result record before the next call begins. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}
variable {cfg : Input} {st mid post : St} {caller : Ctx} {recv : E .t_value}
  {fn : Ref} {fns : List Ref} {s t u : T} {out : E .t_out}
  {x y z : Flow.Val} {after : St} {more : List Ref}

inductive Calls (cfg : Input) (caller : Ctx) (recv : E .t_value) :
    St → List Ref → Flow.Val → St → Flow.Val → Prop where
  | nil (st : St) (v : Flow.Val) : Calls cfg caller recv st [] v st v
  | cons {st mid after : St} {x y z : Flow.Val} {fn : Ref} {fns : List Ref}
      {args : E (.seq .t_value)} {out : E .t_out}
      (actual : args.val = Formal.argv [x])
      (call : Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out))
      (value : out.val = DefaultCall.answer mid y)
      (tail : Calls cfg caller recv mid fns y after z) :
      Calls cfg caller recv st (fn :: fns) x after z

theorem Calls.append (a : Calls cfg caller recv st fns x mid y)
    (b : Calls cfg caller recv mid more y after z) :
    Calls cfg caller recv st (fns ++ more) x after z := by
  induction a with
  | nil => exact b
  | cons actual call value _ ih => exact .cons actual call value (ih b)

theorem Calls.split (run : Calls cfg caller recv st (fns ++ more) x after z) :
    ∃ mid y, Calls cfg caller recv st fns x mid y ∧ Calls cfg caller recv mid more y after z := by
  induction fns generalizing st x with
  | nil => exact ⟨st,x,.nil _ _,run⟩
  | cons fn fns ih =>
    cases run with
    | cons actual call value tail =>
      obtain ⟨mid,y,a,b⟩ := ih tail
      exact ⟨mid,y,.cons actual call value a,b⟩

theorem Calls.append_iff :
    Calls cfg caller recv st (fns ++ more) x after z ↔
      ∃ mid y, Calls cfg caller recv st fns x mid y ∧ Calls cfg caller recv mid more y after z :=
  ⟨Calls.split,fun ⟨_,_,a,b⟩ => a.append b⟩

def Called (cfg : Input) (st : St) (fn : Ref) (recv : E .t_value) (p : Package)
    (x : Flow.Val) (post : St) :=
  DefaultCall.Called cfg st fn Binding.root recv p.cmds (Binding.origin p.text) [x] post

theorem Calls.cons_iff (first : Called cfg st fn recv p x mid) :
    Calls cfg caller recv st (fn :: fns) x after z ↔
      Calls cfg caller recv mid fns (p.output x) after z := by
  constructor
  · intro trace
    cases trace with
    | cons actual call value tail =>
      obtain ⟨rfl,rfl⟩ := (first.observe actual caller _ _).mp ⟨_,call,value⟩
      exact tail
  · intro tail
    have input : first.input.actual.terms.val = Formal.argv [x] := rfl
    obtain ⟨_,call⟩ := first.exists_run caller input
    exact .cons input call ((first.iff input).mp call) tail

structure Active (st : St) (recv : E .t_value) (x : Flow.Val) : Prop where
  basis : Basis st.val
  receiver : Invariant.Value st.val recv.val
  value : Invariant.Value st.val (.val x)

theorem Active.enter (h : Active st recv x) (here : Body st.val fn p) :
    Entering.Ready st fn Binding.root recv p.cmds (Binding.origin p.text) [x] := by
  refine ⟨h.basis.state,here,Binding.origin_ok _,h.receiver,h.basis.thrower,?_,
    ArgObject.decimal (by change 1 ≤ 10^10; decide)⟩
  intro v member
  obtain rfl := List.mem_singleton.mp member
  exact h.value

theorem Active.next (h : Active st recv x) (called : Called cfg st fn recv p x mid) :
    Active mid recv (p.output x) :=
  ⟨h.basis.later called.final.1 called.preserved.1,h.receiver.later called.preserved.1,
    called.final.2⟩

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.Calls.append
#print axioms JsProof.JSCert.Source.Pipe.Calls.split
#print axioms JsProof.JSCert.Source.Pipe.Calls.append_iff
#print axioms JsProof.JSCert.Source.Pipe.Calls.cons_iff
#print axioms JsProof.JSCert.Source.Pipe.Active.enter
#print axioms JsProof.JSCert.Source.Pipe.Active.next
