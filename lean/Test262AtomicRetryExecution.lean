import Test262AtomicRetryDriver

/-!
The idle script cannot wake anyone. Two-agent clients validate every terminating history through raw byte operations, waiter selection, the complete assertion list and both report reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

open AtomicNotify (State notify)

abbrev SourceState := State Unit

def fresh : SourceState := ⟨(),fun _ => [],[]⟩

def totalChecks : Client → Nat
  | .idle => 1
  | .pair .shared => 4
  | .pair (.split _) => 6

def baseline : Client → List Nat × List Text
  | .idle => ([0],[])
  | .pair m => (observed m [1,1],[ascii "ok",ascii "ok"])

def run (_strict : Bool) (p : Program) : Option Nat := do
  guard (decide (p.checks = prescribed p.client))
  let (ns,rs) := baseline p.client
  guard (evaluate p.checks ns rs)
  pure (totalChecks p.client)

/-- The no-waiter source uses a 2-element Int32Array and a separate
temporary one-element view for the helper's capability check. -/
def Idle (checks : List Claim) : Prop :=
  let v := View.short
  let l := v.layout
  (Notice.mk (.nat 1) (.nat 1)).check l = some (4,.finite 1) ∧
  AtomicAccess.access .load l.target AtomicCell.firstIndex () =
    (.ok (location l 0),()) ∧
  AtomicAccess.access .add l.target AtomicCell.firstIndex () =
    (.ok (location l 0),()) ∧
  (∀ little rs, Ready v 1 0 rs →
    ∃ t, Serial v.format (v.data little) rs zeros t ∧ (v.data little).read t = 1 ∧
      (v.counter little).read t = 0) ∧
  (∀ s : SourceState, s.waiting 4 = [] →
    let hit := notify 0 4 (.finite 1) s
    hit.1 = 0 ∧ hit.2.events = s.events ∧
    (∀ k, hit.2.waiting k = s.waiting k) ∧ evaluate checks [hit.1] [] = true)

theorem serial_framed {span count : Span}
    (ok : Serial f count rs h t) (apart : count.Apart span) :
    span.read t = span.read h := by
  induction ok with
  | nil => rfl
  | @cons _ _ _ r _ _ _ ih => exact ih.trans (r.framed _ apart)

theorem idle : Idle (prescribed .idle) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro little rs history
    have start : (View.short.data little).read zeros = 0 :=
      Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
    obtain ⟨t,steps,ready⟩ := history.serial (by decide) _ rfl start
    refine ⟨t,steps,ready,(serial_framed steps (AtomicAgent.separate .short little).1).trans ?_⟩
    exact Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  · intro s blank
    obtain ⟨n,_,es,queues⟩ := AtomicNotify.vacant 0 4 (.finite 1) s blank
    refine ⟨n,es,queues,?_⟩
    change (notify 0 4 (.finite 1) s).1 = 0 at n
    rw [n]
    rfl

def Drained (m : Mode) (cs : List Command) (first : Agent) (checks : List Claim) :=
  (m = .shared ∨ first = .b) ∧
  (∃ t, Actual m 0 fresh cs t ∧ (∀ k, t.waiting k = []) ∧
    t.events = [.wake first.id,.wake first.other.id]) ∧
  (∀ r s, Receive first r → Receive first.other s →
    evaluate checks (observed m (counts cs)) ((report r ++ report s).map Prod.snd) = true) ∧
  (∀ little rs actions, Ready m.view 2 0 rs → Weave (arrivals cs) rs actions →
    ∃ t, Joint (m.span little) actions zeros t ∧ Clear (m.span little) t ∧
      (m.span little).count.read t = 2)

theorem drained (ok : Steps m .empty cs (.done first)) :
    Drained m cs first (prescribed (.pair m)) := by
  obtain ⟨t,actual,post⟩ := ok.actual (initial (base := fresh) (fun _ => rfl))
  refine ⟨(delivered ok).2.2,⟨t,actual,?_,post.emitted⟩,
    fun _ _ => verify ok,fun little _ _ ready weave =>
      weave.physical (m.span little) ready (by decide)⟩
  intro k
  by_cases aKey : k = m.key .a
  · rw [aKey,post.active]
    cases m <;> rfl
  by_cases bKey : k = m.key .b
  · rw [bKey,post.active]
    cases m <;> rfl
  exact post.other k (by intro x; cases x <;> assumption)

end JsProof.Test262.AtomicRetry
