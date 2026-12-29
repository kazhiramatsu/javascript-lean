import Test262AtomicCapturedCalls

/-!
Both source assertions must hold together. On an exception the capacity in the second assertion still comes from the first conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCaptured
open Objects.TypedArrays (Element Fixed Witness Capacity)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)
open TypedArraySetup (Extent)
open AtomicCell (Step Call Log)

def Change.detached (m : Change) := decide (m = .detach)

structure Program where
  change : Change
  form : Form
  expectedBytes : Nat
  deriving Lean.ToExpr, Repr

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.form.compatible p.change && decide (byteLength p.change.last = p.expectedBytes)
  then some 2 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  form : p.form.compatible p.change = true
  setup : p.change.Realized
  calls : ∀ prior resume, p.form.perform p.change resume (p.change.begin prior) =
    (p.form.result,p.change.endState prior)
  after : byteLength p.change.last = p.expectedBytes
  count : n = 2

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next yes =>
      obtain ⟨compatible,post⟩ := (Bool.and_eq_true _ _).mp yes
      exact ⟨compatible,p.change.realized,observed compatible,of_decide_eq_true post,
        (Option.some.inj ok).symm⟩
    · cases ok
  · intro ok
    rw [ok.form,decide_eq_true ok.after,ok.count]; rfl

theorem Runs.assertions (ok : Runs strict p n) (prior : Nat) (resume : Resume) :
    let (answer,s) := p.form.perform p.change resume (p.change.begin prior)
    answer = p.form.result ∧ byteLength s.capacity = p.expectedBytes ∧
      s.hooks = prior + 1 ∧ p.change.Realized := by
  rw [ok.calls]
  exact ⟨rfl,ok.after,rfl,ok.setup⟩

theorem Runs.capture (ok : Runs strict p n) (prior : Nat) (expands : p.change.growing = true) :
    AtomicAccess.access p.form.op (Form.target p.change) p.change.convert (p.change.begin prior) =
      (.error .rangeError,p.change.endState prior) ∧
    AtomicAccess.access p.form.op ⟨some p.change.after,p.change.shared⟩
        (fun now => (.ok 0,now)) (p.change.endState prior) =
      (.ok ((AtomicAccess.Checked.mk p.change.after 1).loc 0),p.change.endState prior) :=
  grew ok.form expands prior

end JsProof.Test262.AtomicCaptured
