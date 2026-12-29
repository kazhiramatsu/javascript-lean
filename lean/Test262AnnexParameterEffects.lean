import Test262AnnexParameterSample

/-!
The sample values are determined by the formal argument, fallback or lexical initializer. A writable caller alias is sampled first as undefined, then as its assigned value before publication. Every wrapper leaves only the declared global snapshots in the projection of f and its samples.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexParameter
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)

structure Flow (p : Program) (s t u v : State) : Prop where
  start : seed p.origin = some s
  setup : AnnexEval.Aliases .absent p.origin.home false (names p.origin.path p.block.form) s t
  before : Sample p.origin "init" p.first t u
  rest : Interval p u v

theorem Flow.count (done : Flow p s t u v) : t.checked = 0 :=
  done.setup.count.trans (initial_seed done.start).2

theorem Flow.first (done : Flow p s t u v) : load p.origin t = some p.origin.first :=
  first_read (initial_cell done.start done.setup)

theorem Flow.preserved (done : Flow p s t u v) : Cell p.origin.home .f u (initial p.origin) :=
  done.before.preserved (by decide) (initial_cell done.start done.setup)

theorem Flow.snapshot (done : Flow p s t u v) (wrapped : p.origin.home = .caller) :
    Slot u "init" p.origin.first ∧ Slot u p.origin.slot .undef ∧ u.checked = 0 := by
  obtain ⟨init,other⟩ := setup_slots done.start done.setup wrapped
  have op := done.before.capture wrapped done.first
  have diff : key p.origin.slot ≠ key "init" := by
    cases p.origin <;> first | exact (by decide : key "after" ≠ key "init")
                              | exact (by decide : key "changed" ≠ key "init")
  exact ⟨init.store op,other.keep op diff,op.frames.2.2.2.trans done.count⟩

theorem second_eq {o : Origin} (blocked : ¬Eligible o.path .f) : o.second = o.first := by
  cases o with
  | writable => exact False.elim (blocked ((allowed_iff _).mpr ⟨_,rfl⟩))
  | _ => rfl

theorem from_entry (held : Cell o.home .f u (initial o))
    (no : ¬ Eligible o.path .f) (step : Entered o.home o.path b u w) :
    load o w = some o.second ∧ Cell o.home .f w (initial o) := by
  obtain ⟨g,l,_⟩ := step.framed no
  have kept : Cell o.home .f w (initial o) := by
    unfold Cell; rw [g,l];exact held
  rw [second_eq no]
  exact ⟨first_read kept,kept⟩

theorem Flow.direct (done : Flow p s t u v) (script : p.origin.home = .global) :
    p.origin.first = p.first.value ∧ p.origin.second = p.second.value ∧ v.checked = 2 ∧
    v.globals.own (key "f") = none := by
  obtain ⟨value,state⟩ := done.before.direct script done.first
  cases done.rest with
  | mutableName eq => rw [eq] at script;cases script
  | protectedName no step check =>
    obtain ⟨read,kept⟩ := from_entry done.preserved no step
    obtain ⟨right,endEq⟩ := check.direct script read
    have h : initial p.origin = none := by
      cases e : p.origin <;> rw [e] at script <;> first | rfl | cases script
    rw [script,h] at kept
    refine ⟨value,right,?_,?_⟩
    · rw [endEq]; dsimp only;rw [step.checked,state];dsimp only;rw [done.count]
    · rw [endEq];exact kept.1

def Captured (p : Program) (v : State) :=
  Slot v "init" p.origin.first ∧ Slot v p.origin.slot p.origin.second ∧
    v.checked = 0 ∧ v.globals.own (key "f") = none

theorem Flow.recorded (done : Flow p s t u v) (wrapped : p.origin.home = .caller) :
    Captured p v := by
  obtain ⟨left,right,zero⟩ := done.snapshot wrapped
  have preserved := done.preserved
  cases done.rest with
  | protectedName no step capture =>
    obtain ⟨read,kept⟩ := from_entry preserved no step
    have op := capture.capture wrapped read
    obtain ⟨g,l,n⟩ := step.framed no
    rw [wrapped] at kept
    have diff : key "init" ≠ key p.origin.slot := by
      cases p.origin <;> first | exact (by decide : key "init" ≠ key "changed")
                                | exact (by decide : key "init" ≠ key "after")
    have diff' : key Name.f.spelling ≠ key p.origin.slot := by
      cases p.origin <;> first | exact (by decide : key "f" ≠ key "changed")
                                | exact (by decide : key "f" ≠ key "after")
    refine ⟨Slot.keep ?_ op diff,Slot.store (old := .undef) ?_ op,
      op.frames.2.2.2.trans (n.trans zero),(op.cell kept diff').2⟩
    · unfold Slot;rw [g];exact left
    · unfold Slot;rw [g];exact right
  | mutableName eq written capture step =>
    unfold Captured
    rw [eq] at preserved capture step left right ⊢
    obtain ⟨read,g⟩ := AnnexEval.local_written written
    rename_i n _ _
    have op := capture.capture (r := num n) rfl (by rw [load,show (Origin.writable n).home = .caller from rfl,read];rfl)
    have yes : Eligible [] .f := fun _ hit => nomatch hit
    cases step with
    | keep _ no => exact False.elim (no yes)
    | publish _ _ copy =>
      have gl := copy.isolated rfl
      have passed : Cell .caller .f _ (some _) := AnnexScript.written preserved written
      have clean := op.cell passed (by exact (by decide : key "f" ≠ key "changed"))
      have num := (AnnexEval.write_frames written).2.2
      refine ⟨?_,?_,copy.unchanged.trans (op.frames.2.2.2.trans (num.trans zero)),?_⟩
      · unfold Slot; rw [gl]
        exact Slot.keep (by unfold Slot; rw [g]; exact left) op
          (by exact (by decide : key "init" ≠ key "changed"))
      · unfold Slot; rw [gl]
        exact Slot.store (old := .undef) (by unfold Slot;rw [g];exact right) op
      · rw [gl];exact clean.2

end JsProof.Test262.AnnexParameter
