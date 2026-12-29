import Test262GeneratorResourceRead
import Test262GeneratorResourceSync
import Test262GeneratorResourceLaws

/-!
The execution predicate quantifies over actual iterators, marked
observations and both FIFOs. Derive a short acceptance condition from
the general execution theorem, so per-source replay does not normalize
the scheduler. Unsupported method combinations have no certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)

def Checks (p : Program) (m : Mode) : Prop :=
  if p.asynchronous then
    ∃ s t, begin m p.initial = some s ∧ Run m p.assigned s (duration m) t ∧
      Closed m p.initial p.assigned t ∧ p.done = none ∧ t.fr.marks = p.snapshots
  else
    m = .sync ∧ ∃ done s, sync p.initial p.assigned = some (done,s) ∧
      p.done = some done ∧ s.fr.marks = p.snapshots

def Passed (asynchronous : Bool) (p : Program) :=
  p.asynchronous = asynchronous ∧ ∃ m, p.mode = some m ∧ Checks p m

def expectValues (p : Program) (m : Mode) : Bool :=
  let b := p.initial
  let v := p.assigned
  if p.asynchronous then
    decide (p.done = none ∧ [b,b,b,v] = p.snapshots)
  else
    decide (m = .sync ∧ p.done = some true ∧ [b,b,v] = p.snapshots)

theorem match_iff (p : Program) (m : Mode) :
    expectValues p m = true ↔ Checks p m := by
  unfold expectValues Checks
  dsimp only
  cases p.asynchronous with
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true),
      decide_eq_true_eq,synchronous]
    constructor
    · rintro ⟨rfl,done,marks⟩
      exact ⟨rfl,_,_,rfl,done,marks⟩
    · rintro ⟨rfl,_,_,eq,done,marks⟩
      cases eq
      exact ⟨rfl,done,marks⟩
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,decide_eq_true_eq]
    constructor
    · rintro ⟨done,marks⟩
      obtain ⟨s,t,init,ran,post⟩ := executed m p.initial p.assigned
      exact ⟨_,_,init,ran,post,done,by rw [post.1]; exact marks⟩
    · rintro ⟨_,_,_,_,post,done,marks⟩
      rw [post.1] at marks
      exact ⟨done,marks⟩

def verify (asynchronous : Bool) (p : Program) :=
  decide (p.asynchronous = asynchronous) && p.mode.any (expectValues p)

theorem verified_iff {a p} : verify a p = true ↔ Passed a p := by
  rw [verify,Passed,Bool.and_eq_true_iff,decide_eq_true_eq]
  cases p.mode with
  | none =>
    constructor
    · rintro ⟨_,bad⟩;cases bad
    · rintro ⟨_,_,bad,_⟩;cases bad
  | some m =>
    constructor
    · rintro ⟨id,ok⟩
      exact ⟨id,m,rfl,(match_iff p m).mp ok⟩
    · rintro ⟨id,_,eq,ok⟩
      cases eq
      exact ⟨id,(match_iff p m).mpr ok⟩

def Pass (asyncHelper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed asyncHelper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {a : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify a p = true) (mode : Bool) : Pass a mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified_iff.mp yes⟩

end JsProof.Test262.GeneratorResource
