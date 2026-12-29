import Test262AtomicFifoRead

/-!
The checked claim classifies all terminal schedules in the admitted protocol. Each accepted client has a concrete successful and an unsuccessful order on the same source. The claim count concerns a complete successful run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicFifo
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicRetry (Notice Arg)


open AtomicBatch (held called park)
open AtomicNotify (State notify)

def canonical (k : Kind) : Program :=
  match k with
  | .spin => ⟨.spin,some 1,1,none⟩
  | .lock big => ⟨.lock big,none,1,some (ascii "ok")⟩

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p = canonical p.kind then some p.kind.probes else none

def DifferentResult (k : Kind) :=
  ∃ ops ans after v, Transcript k agents ops ans after v ∧ v ≠ .success

theorem possible_failure (k : Kind) : DifferentResult k := by
  cases k with
  | spin => exact ⟨_,_,_,_,reordered,by intro h; cases h⟩
  | lock big => exact ⟨_,_,_,_,mismatch big,by intro h; cases h⟩

def WakeContract (k : Kind) :=
  ∀ (i : Nat), AtomicRetry.delay none = some .infinity ∧
    AtomicCell.integer k.view.format (k.view.word 0) = some 0 ∧
    ∃ r, AtomicRetry.block (i+1) .infinity k.layout 0
      (inspected k.layout 0).reply.result = some r ∧
      AtomicRetry.resume r (called i) = some (ascii "ok") ∧
      ∀ e t, AtomicRetry.resume r e = some t → e = called i ∧ t = ascii "ok"

def Classified (k : Kind) :=
  ∀ starts ops ans after v, Transcript k starts ops ans after v →
    Realized k starts ops ans after v AtomicRetry.fresh

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  claims : p = canonical p.kind
  total : n = p.kind.probes
  capability : AtomicRetry.Capability p.kind.view.layout.big
  memory : ∀ i ∈ agents, ∀ little, ∀ spins, Device p.kind.view 0
      (p.kind.turn spins) p.kind.ending ∧
      (p.kind.span little (p.kind.gate i)).Apart (p.kind.span little 0)
  passing : ∀ starts, ValidOrder p.kind starts →
    Transcript p.kind starts (paired starts) (starts.map some) [] .success
  failure : DifferentResult p.kind
  wake : WakeContract p.kind
  exactResult : Classified p.kind

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    · rename_i claims
      cases ok
      exact ⟨claims,rfl,AtomicAgent.capability _,fun _ m e r =>
        ⟨turn _ r,(single _ e m).1⟩,fun _ ok => passing ok,possible_failure _,
        returns _,fun _ _ _ _ _ t => t.concrete⟩
    · cases ok
  · intro ok
    rw [run,ite_eq_left ok.claims,ok.total]

theorem Runs.alternative (ok : Runs strict p n) :
    (∃ ops ans, Transcript p.kind agents ops ans [] .success ∧
      Realized p.kind agents ops ans [] .success AtomicRetry.fresh) ∧
    (∃ ops ans after v, Transcript p.kind agents ops ans after v ∧
      Realized p.kind agents ops ans after v AtomicRetry.fresh ∧ v ≠ .success) := by
  obtain ⟨ops,ans,after,v,t,bad⟩ := ok.failure
  have pass := ok.passing _ (direct _)
  exact ⟨⟨_,_,pass,pass.concrete⟩,⟨ops,ans,after,v,t,t.concrete,bad⟩⟩

end JsProof.Test262.AtomicFifo
