import Test262AsyncAtomicAgentAwait

/-!
The four await points in safeBroadcastAsync and the two parent then registrations use one native Promise queue. The parent can enter its async handler only with the final loaded value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished Body Summary Executed)
open Async (Outcome)

/-- Numeric labels for the native capabilities are private. In order these
are the async broadcast helper, the first and second then results, the
async handler's result, and the ignored result of the adoption call. -/
def blank : Ledger := ({} : Ledger).alloc.alloc.alloc.alloc.alloc

def amount (v : View) : Datum := if v.layout.big then .big 1 else .number (.ofNat 1)

theorem count_value (v : View) : (v.word 1).value = .primitive (amount v) := by
  cases v <;> rfl

def watched (ready : Bool) : List Work := if ready then [.forward] else []

structure Base (s : Ledger) (helper : Async.Promise Work) (adopted : Bool) : Prop where
  fresh : 5 ≤ s.fresh
  first : s.lookup 0 = some helper
  outer : s.lookup 1 = some (.pending [.done])
  last : s.lookup 2 = some (.pending [])
  inner : s.lookup 3 = some (.pending (watched adopted))
  ignored : s.lookup 4 = some (.pending [])
  clean : s.unhandled = []

theorem Base.shifted {s : Ledger} (ok : Base s answer bound) (jobs : List Job) :
    Base (queue s jobs) answer bound :=
  ⟨ok.fresh,ok.first,ok.outer,ok.last,ok.inner,ok.ignored,ok.clean⟩

theorem Base.next {s t : Ledger} (ok : Base s answer bound) (step : Frame s t) :
    Base t answer bound := by
  have old : ∀ k, k < 5 → t.lookup k = s.lookup k :=
    fun k less => step.old k (Nat.lt_of_lt_of_le less ok.fresh)
  refine ⟨?_,(old 0 (by decide)).trans ok.first,(old 1 (by decide)).trans ok.outer,
    (old 2 (by decide)).trans ok.last,(old 3 (by decide)).trans ok.inner,
    (old 4 (by decide)).trans ok.ignored,step.clean⟩
  rw [step.fresh]
  exact Nat.le.step ok.fresh

def scriptStart : Option Ledger := do
  let s ← suspend true blank .undef .broadcast []
  let t ← s.subscribe 0 .enter
  t.subscribe 1 .done

abbrev Launch (s : Ledger) := Base s (.pending [.enter]) false
abbrev Reading (s : Ledger) (v : View) := Base s (.settled (value (amount v)))

theorem launched :
    ∃ s, scriptStart = some s ∧ Launch s ∧ s.queue = [(.broadcast,unit)] := by
  let s := (append (offered blank .undef) [(.broadcast,unit)]).put 0 (.pending [.enter])
  let t := s.put 1 (.pending [.done])
  exact ⟨t,rfl,⟨show 5 ≤ 6 from by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

def relay (s : Ledger) (tag : Work) (x : Datum) (next : Work) : Option Ledger := do
  let t ← pop s tag unit
  suspend true t x next []

theorem relayed (ok : Launch s) (step : s.queue = [(tag,unit)])
    (x : Datum) (next : Work) :
    ∃ t, relay s tag x next = some t ∧ Launch t ∧ t.queue = [(next,value x)] := by
  obtain ⟨t,ran,saved,_,jobs⟩ := suspend_total true (queue s []) ok.clean x next []
  exact ⟨t,repack (popped step) ran,(ok.shifted []).next saved,jobs⟩

def enter (s : Ledger) (v : View) : Option Ledger := do
  let t ← pop s .load (value (amount v))
  let u ← t.settle 0 (value (amount v))
  pop u .enter (value (amount v))

theorem entered (ok : Launch s) (v : View)
    (step : s.queue = [(.load,value (amount v))]) :
    ∃ t, enter s v = some t ∧ Reading t v false ∧ t.queue = [] := by
  let x := queue s []
  let u := x.notify 0 [.enter] (value (amount v))
  have settled : x.settle 0 (value (amount v)) = some u :=
    Async.State.settle_pending (ok.shifted []).first _ rfl
  have prior : ∀ k, k ≠ 0 → u.lookup k = s.lookup k :=
    fun k ne => x.notify_preserves 0 k [.enter] _ (Ne.symm ne)
  exact ⟨queue u [],repack (popped step) (repack settled (popped (s := u) (tail:=[]) rfl)),
    ⟨ok.fresh,x.put_here _ _,
      (prior 1 (by decide)).trans ok.outer,(prior 2 (by decide)).trans ok.last,
      (prior 3 (by decide)).trans ok.inner,(prior 4 (by decide)).trans ok.ignored,
      ok.clean⟩,rfl⟩

structure Started (v : View) (s : Ledger) : Prop where
  deferred : ∃ a b c d, scriptStart = some a ∧ a.queue = [(.broadcast,unit)] ∧
    relay a .broadcast .undef .counter = some b ∧ b.queue = [(.counter,unit)] ∧
    relay b .counter .undef .yielded = some c ∧ c.queue = [(.yielded,unit)] ∧
    relay c .yielded (amount v) .load = some d ∧ d.queue = [(.load,value (amount v))] ∧
    enter d v = some s
  reading : Reading s v false
  empty : s.queue = []

theorem started (v : View) : ∃ s, Started v s := by
  obtain ⟨a,first,readyA,queueA⟩ := launched
  obtain ⟨b,second,readyB,queueB⟩ := relayed readyA queueA .undef .counter
  obtain ⟨c,third,readyC,queueC⟩ := relayed readyB queueB .undef .yielded
  obtain ⟨d,last,readyD,queueD⟩ := relayed readyC queueC (amount v) .load
  obtain ⟨s,run,reading,idle⟩ := entered readyD v queueD
  exact ⟨s,⟨a,b,c,d,first,queueA,second,queueB,third,queueC,last,queueD,run⟩,reading,idle⟩

end JsProof.Test262.AsyncAtomicAgent
