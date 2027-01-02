import JSourcePipePlan
import JSourcePipeLaunch

/-!
The Flow caller connects the real return values with binds. Launch uses
a JSCert derivation for each creation and call. Compare every completion
and world, with the identical receiver and input in both executions.
-/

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

def Matches (cfg : Input) (caller : Ctx) (recv : E .t_value) (st : St)
    (ps : List Package) (x : Flow.Val) (s t : Flow.World) (q : Flow.Reply) :=
  ∃ post y, Launch cfg caller recv st ps x post y ∧ q = .ok y ∧ t = s

theorem Session.matches_iff (h : Session cfg st n ps recv x mid after)
    (caller : Ctx) (s t : Flow.World) (q : Flow.Reply) :
    Matches cfg caller recv st ps x s t q ↔ q = .ok (apply ps x) ∧ t = s := by
  constructor
  · rintro ⟨post,y,run,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((h.iff _ _ _).mp run).2,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,(h.iff caller _ _).mpr ⟨rfl,rfl⟩,rfl,rfl⟩

def Agrees (cfg : Input) (m : Flow.Module) (cs : Flow.Contracts)
    (st : St) (recv : E .t_value) (i : Nat) (ps : List Package) (x : Flow.Val) :=
  ∃ subject, recv.val = .val subject ∧
    ∀ (caller : Ctx) (s t : Flow.World) (q : Flow.Reply),
      (Flow.Runs (Flow.system m) (program m subject i ps.length x) s q t ↔
        Matches cfg caller recv st ps x s t q) ∧
      (Flow.Runs (Flow.guarded m cs) (program m subject i ps.length x) s q t ↔
        Matches cfg caller recv st ps x s t q)

theorem Session.agrees (h : Session cfg st n ps recv x mid after) (table : Linked m cs i ps) :
    Agrees cfg m cs st recv i ps x := by
  obtain ⟨subject,same⟩ : ∃ subject, recv.val = .val subject :=
    Stored.typed h.input.receiver.typed h.input.receiver.clean
  refine ⟨subject,same,fun caller s t q => ?_⟩
  have result := (h.matches_iff caller s t q).symm
  exact ⟨(table.run_iff subject x s t q).trans result,(table.guarded_iff subject x s t q).trans result⟩

theorem Session.executable (h : Session cfg st n ps recv x mid after) (table : Linked m cs i ps)
    (caller : Ctx) (s : Flow.World) :
    ∃ subject k, recv.val = .val subject ∧
      ∀ fuel ≥ k, ∀ q t,
        Flow.run (Flow.expand m) fuel (program m subject i ps.length x) s = .done q t ↔
          Matches cfg caller recv st ps x s t q := by
  obtain ⟨subject,same⟩ : ∃ subject, recv.val = .val subject :=
    Stored.typed h.input.receiver.typed h.input.receiver.clean
  obtain ⟨k,large⟩ := table.terminates subject x s
  refine ⟨subject,k,same,fun fuel bound q t => ?_⟩
  rw [large fuel bound,h.matches_iff]
  exact ⟨fun eq => Flow.Attempt.done.inj eq.symm,fun ⟨a,b⟩ => by rw [a,b]⟩

theorem from_sources {texts : List String} (cfg : Input) (parsed : parse texts = some ps)
    (receiver : Invariant.Value F.state_initial_0.val recv.val)
    (value : Invariant.Value F.state_initial_0.val (.val x)) :
    texts = ps.map Package.text ∧
    (∀ p ∈ ps, Flow.ModuleResult p.text (Param.program p.cmds) [Param.contract (Param.form p.cmds)]) ∧
    (ps ≠ [] → Flow.Verified (functions 0 ps) (contracts 0 ps)) ∧
    (∃ n mid after, Session cfg F.state_initial_0 n ps recv x mid after) ∧
    Agrees cfg (functions 0 ps) (contracts 0 ps) F.state_initial_0 recv 0 ps x := by
  obtain ⟨n,counter⟩ := initial_typed_state.allocation
  have input : Active F.state_initial_0 recv x := ⟨basis,receiver,value⟩
  obtain ⟨mid,after,session⟩ := launch cfg input counter ps
  exact ⟨(source_binding parsed).1,(source_binding parsed).2,verified,⟨n,mid,after,session⟩,
    session.agrees (linked ps)⟩

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.Session.matches_iff
#print axioms JsProof.JSCert.Source.Pipe.Session.agrees
#print axioms JsProof.JSCert.Source.Pipe.Session.executable
#print axioms JsProof.JSCert.Source.Pipe.from_sources
