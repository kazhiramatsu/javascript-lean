import Test262IteratorSymbolWriteRealm

/-! The first helper call consumes the same heap in which the global
write occurred and the exception was caught. A final frame check also
preserves the intrinsic iterator and its property on Array.prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorSymbolWrite
open Objects
open IteratorMapped (Action prepare Prepared prepared Checked checked step Group)
open IteratorConsumer (beginHelper Began began)
open IteratorTrace (Cell Memory)

structure Program where
  typeError : Bool
  array : List Nat
  action : Action
  expected : Values.Datum
  deriving Repr, Lean.ToExpr

def cmd (p : Program) : IteratorMapped.Command := .next .first none false p.expected

def run (p : Program) : Option Memory := do
  let (b,t) ← prepare updated (.plain p.array)
  let f : IteratorMapped.Functions := ⟨b,p.action,none⟩
  let (i,u) ← beginHelper (IteratorMapped.context f) .map t b.source (.object IteratorInputs.callback)
  step ⟨f,i,none⟩ u (cmd p)

def Mapped (p : Program) (h : Memory) := ∃ b t i u,
  Prepared updated (.plain p.array) b t ∧
  Began (IteratorMapped.context ⟨b,p.action,none⟩) .map t b.source (.object IteratorInputs.callback) i u ∧
  Checked ⟨⟨b,p.action,none⟩,i,none⟩ u (cmd p) h

theorem mapped {p h} (ok : run p = some h) : Mapped p h := by
  unfold run at ok
  obtain ⟨⟨b,t⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,started,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨b,t,i,u,prepared created,began started,checked ran⟩

def check (p : Program) := p.typeError && (run p).any intact

def Verified (p : Program) :=
  (∀ ops, Objects.Set ops initial globalId nameKey .undef (.object globalId)
    initial.nodes.length (.normal true,updated)) ∧
  IteratorMapped.Read updated globalId nameKey .undef ∧
  p.typeError = true ∧ (∀ ops : Invocation.Operations Cell,
    Invocation.getV ops updated .undef iteratorKey = some (.typeError,updated)) ∧
  Intact updated ∧ ∃ h, Mapped p h ∧ Intact h

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨typeError,ran⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨write,global_read.2,typeError,fails,independent.1,?_⟩
  cases hit : run p with
  | none => rw [hit] at ran; cases ran
  | some h =>
    rw [hit] at ran
    exact ⟨h,mapped hit,preserved ran⟩

end JsProof.Test262.IteratorSymbolWrite
