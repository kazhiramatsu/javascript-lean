import Test262AtomicFifoLayout

/-!
The spin client stores one into a dedicated slot. The lock client compares zero and exchanges one atomically. Any finite number of failed competing compareExchange calls while busy only read the previous one. The lock is released after the parent has recorded the first report.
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

/-- A sequentially consistent lane fragment whose records include their
expected scalar result. The endpoint can be the precondition of the next
fragment, even if a different worker owns that fragment. -/
inductive Device (v : View) : Nat → List Record → Nat → Prop where
  | stop : Device v n [] n
  | step : r.Checked v.format → r.call.step.atomic = true →
      Device v r.reply.word rs after → Device v r.prior (r::rs) after

theorem Device.physical (ok : Device v before rs after) (a : Span)
    (width : a.width = v.format.width) (initial : a.read h = before) :
    ∃ t, Serial v.format a rs h t ∧ a.read t = after := by
  induction ok generalizing h with
  | stop => exact ⟨h,.nil,initial⟩
  | @step r rs after checked _ _ ih =>
    obtain ⟨t,trace,last⟩ := ih (AtomicCell.Record.observes checked width initial)
    exact ⟨t,.cons initial checked trace,last⟩

theorem Device.append (left : Device v a rs b) (right : Device v b ss c) :
    Device v a (rs ++ ss) c := by
  induction left with
  | stop => exact right
  | step checked sc _ ih => exact .step checked sc (ih right)

theorem Device.ordered (ok : Device v a rs b) :
    ∀ r ∈ rs, r.call.step.atomic = true := by
  induction ok with
  | stop => intro r mem; cases mem
  | step _ sc _ ih =>
    intro r mem
    cases mem with
    | head => exact sc
    | tail _ rest => exact ih _ rest

def readBit (v : View) (x : Nat) : Record :=
  ⟨⟨.read true,.same (v.word x)⟩,x,⟨.read,x,x⟩⟩

def writeBit (v : View) (x y : Nat) : Record :=
  ⟨⟨.write true (v.word y),.same (v.word y)⟩,x,⟨.write,y,y⟩⟩

def claimLock (v : View) (busy : Bool) : Record :=
  let old := AtomicAgent.bit busy
  ⟨⟨.compare (v.word 0) (v.word 1),.same (v.word old)⟩,
    old,⟨if busy then .read else .modify,old,1⟩⟩

theorem bitChecks (v : View) :
    (readBit v 0).Checked v.format ∧ (readBit v 1).Checked v.format ∧
    (writeBit v 0 1).Checked v.format ∧ (writeBit v 1 0).Checked v.format ∧
    (claimLock v false).Checked v.format ∧ (claimLock v true).Checked v.format := by
  cases v <;> exact ⟨⟨.read,rfl⟩,⟨.read,rfl⟩,⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,
    ⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,⟨AtomicCell.transfer_iff.mp rfl,rfl⟩,
    ⟨AtomicCell.transfer_iff.mp rfl,rfl⟩⟩

theorem polling (v : View) (n : Nat) :
    Device v 0 (List.replicate n (readBit v 0)) 0 ∧
    Device v 1 (List.replicate n (claimLock v true)) 1 := by
  induction n with
  | zero => exact ⟨.stop,.stop⟩
  | succ _ ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact ⟨.step (bitChecks _).1 rfl ih.1,.step (bitChecks _).2.2.2.2.2 rfl ih.2⟩

def Kind.turn (k : Kind) (spins : Nat) : List Record :=
  let v := k.view
  match k with
  | .spin => List.replicate spins (readBit v 0) ++ [writeBit v 0 1,readBit v 1]
  | .lock _ => claimLock v false :: (List.replicate spins (claimLock v true) ++
      [readBit v 1,writeBit v 1 0])

def Kind.ending : Kind → Nat
  | .spin => 1
  | .lock _ => 0

theorem turn (k : Kind) (spins : Nat) : Device k.view 0 (k.turn spins) k.ending := by
  obtain ⟨_,read,send,reset,cas,_⟩ := bitChecks k.view
  obtain ⟨zero,busy⟩ := polling k.view spins
  cases k with
  | spin => exact zero.append (.step send rfl (.step read rfl .stop))
  | lock b => exact .step cas rfl (busy.append (.step read rfl (.step reset rfl .stop)))

theorem turn_commit (k : Kind) (little : Bool) (inside : i ∈ agents)
    (free : (k.span little (k.gate i)).read h = 0) (spins : Nat) :
    let a := k.span little (k.gate i)
    ∃ t, Serial k.view.format a (k.turn spins) h t ∧ a.read t = k.ending ∧
      (k.span little 0).read t = (k.span little 0).read h ∧
      (k.span little k.counter).read t = (k.span little k.counter).read h := by
  obtain ⟨waiter,counter,width,_⟩ := single k little inside
  obtain ⟨t,serial,final⟩ := (turn k spins).physical _ width free
  exact ⟨t,serial,final,serial.frame waiter,serial.frame counter⟩

end JsProof.Test262.AtomicFifo
