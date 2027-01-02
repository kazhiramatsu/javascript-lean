import JModelAsyncWaitExposed
import JModelAsyncWaitDelivery

/-!
No competing agent uses the selected key. Drive the reaction plan
with just the suffix emitted by this notification. The assertion count
and scalar versus array route come from the original source reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitNotify
open Test262 Test262.AsyncAtomicNotify
open AsyncAtomicImmediate (ResultLog reserved unitResult)
open AtomicImmediate (fmt area)
open Objects (Heap)
open Flow.Linear (machine)
variable {S H W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool}
  {src : String} {p : AsyncAtomicNotify.Program} {n caller key : Nat}
  {s t : WaitState S} {h k : Heap H} {proto : Prototypes}
  {objects : List Exposed} {out : ResultLog}

structure Trial (p : AsyncAtomicNotify.Program) (n caller key : Nat)
    (s t : WaitState S) (proto : Prototypes) (h k : Heap H)
    (objects : List Exposed) (out : ResultLog) : Prop where
  valid : p.route.allows p.qs.length = true
  tested : p.claims.isEmpty = false
  delayed : AsyncWaitPending.Pending p.env p.qs
  issued : Flow.Runs machine (AsyncWaitExposed.build proto p.route.start p.qs.length) h objects k
  fired : Flow.Runs machine (AsyncWaitWake.all caller key p.route.start p.qs.length) s n t
  jobs : Flow.Runs machine (AsyncWaitDelivery.resume p.qs.length
    (t.events.drop s.events.length) p.claims p.route) reserved out.reports out.ledger
  done : out.reports = [unitResult]

theorem provenance (free : s.waiting key = [])
    (a : Trial p n caller key s t proto h k objects out) :
    n = p.qs.length ∧ p.route.Finished p.qs.length p.claims out := by
  obtain ⟨count,_,effects⟩ := AsyncWaitWake.released free a.fired
  have jobs := a.jobs
  rw [effects] at jobs
  exact ⟨count,(AsyncWaitDelivery.resume_iff (allowed_iff.mp a.valid)).mp jobs⟩

theorem snapshot (free : s.waiting key = []) (little : Bool)
    (a : Trial p n caller key s t proto h k objects out) :
    Issued proto p.route.start p.qs.length h objects k ∧
    Woken s t key p.route.start p.qs.length ∧
    AtomicCell.Serial (fmt p.env.layout) (area p.env.layout little) (observations p.env p.qs)
      Objects.DataViews.zeros Objects.DataViews.zeros ∧
    out.reports = [unitResult] ∧ out.ledger.queue = [] ∧ out.ledger.unhandled = [] := by
  have post := Route.once (allowed_iff.mp a.valid) (provenance free a).2
  exact ⟨AsyncWaitExposed.installed a.issued,(AsyncWaitWake.released free a.fired).2.1,
    (observed (AsyncWaitPending.pending_iff.mp a.delayed) little).1,a.done,post.2⟩

def Evidence (caller key : Nat) (s : WaitState S) (proto : Prototypes) (h : Heap H)
    (p : AsyncAtomicNotify.Program) (n : Nat) :=
  ∃ t k objects out, Trial p n caller key s t proto h k objects out

theorem result_iff (free : s.waiting key = []) :
    AsyncAtomicNotify.Runs strict p n ↔ Evidence caller key s proto h p n := by
  constructor
  · rintro ⟨rfl,allowed,tested,delayed,passed⟩
    obtain ⟨report,ran⟩ := Route.total allowed p.claims
    let t := (wake caller key p.route.start p.qs.length s).2
    have count := (notify_all caller key p.route.start p.qs.length s free).1
    have fired : Flow.Runs machine (AsyncWaitWake.all caller key p.route.start p.qs.length)
        s p.qs.length t := AsyncWaitWake.all_iff.mpr (Prod.ext count rfl)
    refine ⟨t,_,_,report,allowed_iff.mpr allowed,tested,AsyncWaitPending.pending_iff.mpr delayed,
      AsyncWaitExposed.build_iff.mpr rfl,fired,?_,(Route.once allowed ran).1.mpr passed⟩
    rw [(AsyncWaitWake.released free fired).2.2]
    exact (AsyncWaitDelivery.resume_iff allowed).mpr ran
  · rintro ⟨t,k,xs,o,a⟩
    obtain ⟨rfl,ran⟩ := provenance free a
    have allowed := allowed_iff.mp a.valid
    exact ⟨rfl,allowed,a.tested,AsyncWaitPending.pending_iff.mp a.delayed,
      (Route.once allowed ran).1.mp a.done⟩

theorem file (caller key : Nat) (s : WaitState S) (proto : Prototypes) (h : Heap H)
    (free : s.waiting key = []) :
    AsyncAtomicNotify.Pass strict src ↔ Accepted sys w AsyncAtomicNotify.lex
      AsyncAtomicNotify.parse strict src (fun p => ∃ n, Evidence caller key s proto h p n) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,n,lex,read,ran⟩
    exact ⟨ts,p,lex,read,n,(result_iff free).mp ran⟩
  · rintro ⟨ts,p,lex,read,n,trial⟩
    exact ⟨ts,p,n,lex,read,(result_iff free).mpr trial⟩

end JsProof.JSCert.Registered.AsyncWaitNotify
