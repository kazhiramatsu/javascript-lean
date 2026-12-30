import Test262AwaitReactionRead
import Test262AwaitReactionJobs

/-!
End-to-end async Script claim. Assertions run after suspension. The host sees no pending rejection at Script exit or after the final helper callback. The narrow transient rejection occurs inside a single synchronous segment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitReaction
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open Deferred (Batch Driver Transition Execution)

theorem completed (ok : Ended p s t) :
    ∃ added, p.history = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added :=
  ok.1.queue

theorem operand_resolution (p : Program) :
    Resolved (prepare p).input (match p.before with
      | [(.thenJob _ f,_)] => .later f
      | _ => .now p.outcome) := by
  apply resolve_iff.mp
  cases p <;> rfl

theorem transient_rejection :
    let pending := ({} : Async.State Tag).alloc.alloc
    let rejected := pending.notify 1 [] abrupt
    pending.settle 1 abrupt = some rejected ∧ rejected.unhandled = [1] ∧
      ∃ waiting, rejected.subscribe 1 .resume = some waiting ∧
        waiting.unhandled = [] ∧ waiting.queue = [(.resume,abrupt)] :=
  ⟨rfl,rfl,_,rfl,rfl,rfl⟩

theorem launched (ok : Ended p s t) :
    s.tasks.lookup 0 = some (.pending [.report]) ∧
    s.tasks.lookup 2 = some (.pending []) ∧
    s.tasks.unhandled = [] ∧ s.data.comparisons = [] ∧ s.data.reports = [] ∧
    s.data.localX = (prepare p).localX ∧
    ((p.before = [] ∧ s.tasks.lookup 1 = some (.settled p.outcome) ∧
      s.tasks.queue = [(.resume,p.outcome)]) ∨
     (p.before ≠ [] ∧ s.tasks.lookup 1 = some (.pending [.resume]) ∧
      s.tasks.queue = p.before)) := by
  have first := ok.1.start
  cases p <;> cases first <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  all_goals first | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr ⟨(by intro h;cases h),rfl,rfl⟩

theorem held (p : Program) :
    (∀ c ∈ p.expected, c.Valid) := by
  cases p <;> intro c mem <;> cases mem
  all_goals first | rfl | skip
  all_goals rename_i h;cases h
  all_goals first | rfl | (rename_i h;cases h)

def Observed (_strict : Bool) (p : Program) :=
  approved p = true ∧
    ∃ s t, Ended p s t ∧ (∀ c ∈ t.data.comparisons, c.Valid) ∧
      (∀ n, (driver p).run n = some t ↔ p.history.length ≤ n) ∧
      ∃ added, p.history = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added

theorem evaluated {p} (strict : Bool) (ok : approved p = true) : Observed strict p := by
  obtain ⟨s,t,h⟩ := approved_iff.mp ok
  have same : t.data.comparisons = p.expected := h.2.2.2.1
  refine ⟨ok,s,t,h,?_,h.1.replay,completed h⟩
  rw [same]
  exact held p


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.AwaitReaction
