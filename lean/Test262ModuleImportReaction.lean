import Test262AsyncPromise
import Test262ModuleLink

/-!
ECMA-262 §§13.3.10, 16.2.1.11, 27.2. The caller has no other jobs
and the target's namespace has no callable then property. Compare the
two possible orders of installing the reaction and delivering the host
result. A chained observer returns undefined on normal completion.
Its trailing then($DONE,$DONE) must receive exactly this value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleImportReaction

inductive Handler where
  | resume
  | check
  | report
  deriving Repr, DecidableEq

abbrev Engine := Async.State Handler
abbrev Outcome := Async.Outcome

def normal := Async.Outcome.fulfilled (.scalar .undef)
def space := Async.Outcome.fulfilled (.object 0)

def start (settled : Bool) (k : Handler) (o : Outcome) : Option Engine := do
  let q : Engine := {}
  if settled then
    let t ← q.alloc.settle 0 o
    t.subscribe 0 k
  else
    let t ← q.alloc.subscribe 0 k
    t.settle 0 o

structure Ready (k : Handler) (o : Outcome) (q : Engine) : Prop where
  fresh : q.fresh = 1
  scheduled : q.queue = [(k,o)]
  handled : q.unhandled = []
  result : q.lookup 0 = some (.settled o)

theorem ordered (settled : Bool) (k : Handler) {o : Outcome} (valid : o.supported = true) :
    ∃ q, start settled k o = some q ∧ Ready k o q := by
  cases settled with
  | false =>
    let w := ({} : Engine).alloc.put 0 (.pending [k])
    have wait : w.lookup 0 = some (.pending [k]) := Async.State.put_here _ _ _
    refine ⟨w.notify 0 [k] o,?_,rfl,rfl,?_,?_⟩
    · exact Async.State.settle_pending wait o valid
    · cases o <;> rfl
    · exact w.put_here _ _
  | true =>
    let q : Engine := {}
    let t := q.alloc.notify 0 [] o
    have seen : t.lookup 0 = some (.settled o) := q.alloc.put_here _ _
    refine ⟨{t with queue := t.queue ++ [(k,o)],unhandled := t.unhandled.erase 0},?_,rfl,rfl,?_,seen⟩
    · change (q.alloc.settle 0 o >>= fun u => u.subscribe 0 k) = _
      rw [Async.State.settle_pending q.allocated o valid]
      exact Async.State.subscribe_settled seen _
    · cases o <;> rfl

def pop (q : Engine) : Engine := {q with queue := []}

def report (q : Engine) : Option Engine := do
  let waiting ← q.alloc.subscribe q.fresh .report
  (pop waiting).settle q.fresh normal

-- The check handler must have completed normally before using this
-- transition. A rejected branch or a throwing assertion has no such step.
structure Reports (q t : Engine) : Prop where
  sent : report q = some t
  next : t.queue = [(.report,normal)]
  callback : t.lookup 1 = some (.settled normal)
  quiet : t.unhandled = []
  exhausted : (pop t).queue = []

theorem Ready.reported {q : Engine} {o} (h : Ready .check o q) :
    ∃ t, Reports q t := by
  let w := q.alloc.put q.fresh (.pending [.report])
  have wait : (pop w).lookup q.fresh = some (.pending [.report]) := q.alloc.put_here _ _
  refine ⟨(pop w).notify q.fresh [.report] normal,?_,rfl,?_,h.handled,rfl⟩
  · rw [report,Async.State.subscribe_pending q.allocated]
    exact Async.State.settle_pending wait normal rfl
  · have here : ((pop w).notify q.fresh [.report] normal).lookup q.fresh =
        some (.settled normal) := (pop w).put_here _ _
    rw [← h.fresh]
    exact here

inductive Waits (o : Outcome) (late : Bool) : Bool → Prop where
  | direct : start late .resume o = some q → Ready .resume o q → (pop q).queue = [] →
      Waits o late false
  | chain : start late .check o = some q → Ready .check o q → Reports q t → Waits o late true

theorem waits {o : Outcome} (supported : o.supported = true) (late chain : Bool) :
    Waits o late chain := by
  cases chain with
  | false =>
    obtain ⟨q,ok,h⟩ := ordered late .resume supported
    exact .direct ok h rfl
  | true =>
    obtain ⟨q,ok,h⟩ := ordered late .check supported
    obtain ⟨_,r⟩ := h.reported
    exact .chain ok h r

end JsProof.Test262.ModuleImportReaction
