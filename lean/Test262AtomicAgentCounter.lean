import Test262AtomicAgentMailbox

/-!
Realize the parent polling loop and worker's increment in byte memory. The counter is at index one. Its span is disjoint from the data word and all counter operations are atomic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

inductive View where
  | short | cells | words
  deriving Repr, DecidableEq, Lean.ToExpr

def View.layout : View → Layout
  | .short => ⟨false,true,2⟩
  | .cells => ⟨false,true,4⟩
  | .words => ⟨true,true,4⟩

def View.format (v : View) := fmt v.layout
def View.word (v : View) (x : Int) : Scalar :=
  if v.layout.big then .big x else .number x

def View.data (v : View) (little : Bool) := area v.layout little
def View.counter (v : View) (little : Bool) := v.layout.fixed.span little 1

theorem separate (v : View) (little : Bool) :
    (v.data little).Apart (v.counter little) ∧ (v.counter little).Apart (v.data little) := by
  cases v <;> exact ⟨.inr (.inl (Nat.le_refl _)),.inr (.inr (Nat.le_refl _))⟩

def indexOne : AtomicAccess.Request Unit := fun s => (AtomicAccess.numberIndex (.ofNat 1),s)

theorem access (v : View) :
    let l := v.layout
    let second := AtomicAccess.Location.mk l.fixed.record 1 l.fixed.record.view.element.bytes
    let first := AtomicAccess.Location.mk l.fixed.record 0 0
    AtomicAccess.access .add l.target indexOne () = (.ok second,()) ∧
    AtomicAccess.access .load l.target indexOne () = (.ok second,()) ∧
    AtomicAccess.access .store l.target AtomicCell.firstIndex () = (.ok first,()) ∧
    AtomicAccess.access .wait l.target AtomicCell.firstIndex () = (.ok first,()) ∧
    AtomicAccess.access .notify l.target AtomicCell.firstIndex () = (.ok first,()) := by
  cases v <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def mark (v : View) : Record :=
  ⟨⟨.arithmetic false (v.word 1),.discard⟩,0,⟨.modify,0,1⟩⟩

theorem marked (v : View) : (mark v).Checked v.format := by
  cases v <;> exact ⟨AtomicCell.transfer_iff.mp rfl,rfl⟩

def bit (flag : Bool) : Nat := if flag then 1 else 0

theorem compared (v : View) (flag : Bool) :
    v.format.box (inspected v.layout (bit flag)).reply.result = (v.word (bit flag)).value ∧
    ((v.word (bit flag)).value = (v.word 1).value ↔ flag = true) := by
  cases v <;> cases flag <;> exact ⟨rfl,by decide⟩

def counterOp (v : View) : Event → Option Record
  | .load active => some (inspected v.layout (bit active))
  | .announce => some (mark v)
  | _ => none

def counterLog (v : View) (xs : List Event) := xs.filterMap (counterOp v)

theorem step_memory (event : Step s e t) (v : View) :
    match counterOp v e with
    | none => t.active = s.active
    | some r => r.Checked v.format ∧ r.prior = bit s.active ∧ r.reply.word = bit t.active := by
  cases event with
  | spin _ zero => rw [zero]; exact ⟨⟨.read,rfl⟩,rfl,rfl⟩
  | announce zero => rw [zero]; exact ⟨marked _,rfl,rfl⟩
  | see _ one => rw [one]; exact ⟨⟨.read,rfl⟩,rfl,rfl⟩
  | send | miss | take | leave => rfl

theorem counter_memory (steps : Steps s xs t) (v : View) (little : Bool)
    (read : (v.counter little).read h = bit s.active) :
    ∃ k, Serial v.format (v.counter little) (counterLog v xs) h k ∧
      (v.counter little).read k = bit t.active := by
  induction steps generalizing h with
  | done => exact ⟨h,.nil,read⟩
  | @cons s e t rest u event _ ih =>
    have head := step_memory event v
    rw [counterLog,List.filterMap_cons]
    cases op : counterOp v e <;> rw [op] at head
    · have same : t.active = s.active := head
      rw [← same] at read
      exact ih read
    · rename_i r
      obtain ⟨valid,prior,after⟩ := head
      have seen := read.trans prior.symm
      have width : (v.counter little).width = v.format.width := by cases v <;> rfl
      obtain ⟨k,tail,last⟩ := ih ((Record.observes valid width seen).trans after)
      exact ⟨k,.cons seen valid tail,last⟩

theorem finished_counter (steps : Steps (initial messages) xs t) (done : Finished t)
    (v : View) (little : Bool) :
    ∃ k, Serial v.format (v.counter little) (counterLog v xs) zeros k ∧
      (v.counter little).read k = 1 ∧ (v.data little).read k = 0 := by
  obtain ⟨k,serial,last⟩ := counter_memory steps v little (h := zeros)
    (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)
  have active := (steps.preserves (initial_ok _)).prior done.seen
  rw [active] at last
  exact ⟨k,serial,last,(serial.frame (separate v little).2).trans
    (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)⟩

end JsProof.Test262.AtomicAgent
