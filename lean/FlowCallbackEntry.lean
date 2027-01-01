import FlowProfileCompose
import FlowRequestMap
import FlowLinearPort

/-! Attach the selected closure to each invocation. An external caller
sees a single request and reply. The callee computes its answer by a VM
program over the heap, leaving the scanner's probe log untouched. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Entry

open Profile (Call Store)
open Objects.ArrayCallback (Ops Trail Event)
open Observation (exit)
variable {S F A : Type}

abbrev Code (S F A : Type) := Plan (Profile.State S) (F × Call) Reply A
abbrev Body (S F : Type) := F → Call → Linear.Code (Store S) (Objects.Completion Val)

def heap : Linear.Projection (Store S) (Profile.State S) :=
  Linear.projection Profile.State.heap (fun s h => {s with heap := h})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def respond (body : Body S F) (q : F × Call) : Linear.Code (Store S) Reply :=
  (body q.1 q.2).bind fun out => .done (exit id out)

def machine (body : Body S F) := plain (Linear.Port.expand heap (respond body))

def inside (fn : F) (code : Profile.Code S A) : Code S F A :=
  RequestMap.route (Prod.mk fn) code

def Implements (body : Body S F) (fn : F) (ops : Ops S) :=
  ∀ call h, Linear.effect (body fn call) h = ops.invoke h call

variable {body : Body S F} {fn : F} {ops : Ops S} {call : Call}
  {s t : Profile.State S} {r : Reply} {x : Profile.Code S A} {a : A}

theorem entry_iff :
    Runs (machine body) (.send (fn,call)) s r t ↔
      ∃ out, Linear.effect (body fn call) s.heap = some (out,t.heap) ∧
        exit id out = r ∧ s.log = t.log := by
  rw [machine,Linear.Port.send]
  constructor
  · rintro ⟨u,ran,rfl⟩
    change Linear.effect ((body fn call).bind _) s.heap = _ at ran
    rw [Linear.sequence] at ran
    obtain ⟨⟨out,h⟩,ok,done⟩ := Objects.Assign.bind_some_iff.mp ran
    cases done
    exact ⟨out,ok,rfl,rfl⟩
  · rintro ⟨out,ok,rfl,log⟩
    refine ⟨t.heap,?_,?_⟩
    · change Linear.effect ((body fn call).bind _) s.heap = _
      rw [Linear.sequence,ok]
      rfl
    · exact Profile.State.mk.injEq .. |>.mpr ⟨rfl,log.symm⟩

theorem compatible (ok : Implements body fn ops) :
    RequestMap.Matches (Prod.mk fn) (Profile.machine ops) (machine body) := by
  intro c start r t
  rw [entry_iff]
  obtain ⟨h,log⟩ := start
  rw [(Profile.Flat.invoke (ops := ops) (h := h) c log).runs_iff]
  constructor
  · rintro ⟨out,ran,rfl,same⟩
    rw [ok] at ran
    exact ⟨(out,t.heap),ran,Prod.ext rfl ((Profile.State.mk.injEq ..).mpr ⟨rfl,same⟩)⟩
  · rintro ⟨⟨out,u⟩,ran,eq⟩
    change (exit id out,⟨u,log⟩) = (r,t) at eq
    cases eq
    exact ⟨out,(ok _ h).trans ran,rfl,rfl⟩

theorem runs_iff (ok : Implements body fn ops) :
    Runs (machine body) (inside fn x) s a t ↔ Runs (Profile.machine ops) x s a t :=
  RequestMap.runs_iff (compatible ok)

theorem trace_iff (ok : Implements body fn ops) :
    VM.Trace (machine body).expand (VM.start (inside fn x) s) (VM.start (.done a) t) ↔
      VM.Trace (Profile.machine ops).expand (VM.start x s) (VM.start (.done a) t) :=
  RequestMap.trace_iff (compatible ok)

end JsProof.Flow.Callback.Entry
