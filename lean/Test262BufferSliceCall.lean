import Test262BufferSliceMethod

/-!
For each ordinary call, validate the initialized slice against the original assertion.
Each fresh result extends the same heap, even if the requested window is empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlice
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


structure Hit where
  window : Window
  block : Block
  log : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def step (s : Bool) (n : Nat) (trial : Trial) (h : Store) : Option (Hit × Store) :=
  match plan n trial.args with
  | none => none
  | some (w,log) =>
    match invoke s n w .absent h with
    | some (.constructed 1 b (.ready count),t) =>
      if count = w.count ∧ observe s b log trial.expected = true then
        some (⟨w,b,log⟩,t)
      else none
    | _ => none

structure Step (s : Bool) (n : Nat) (trial : Trial) (h : Store) (out : Hit × Store) : Prop where
  planned : plan n trial.args = some (out.1.window,out.1.log)
  selected : Invoked s n out.1.window .absent h
    (.constructed 1 out.1.block (.ready out.1.window.count),out.2)
  checked : observe s out.1.block out.1.log trial.expected = true

theorem step_iff : step s n trial h = some out ↔ Step s n trial h out := by
  constructor
  · intro ok
    unfold step at ok
    split at ok
    · cases ok
    · rename_i w log planned
      split at ok
      · rename_i b count t called
        split at ok
        · rename_i valid
          obtain ⟨rfl,checked⟩ := valid
          cases ok
          exact ⟨planned,invoke_iff.mp called,checked⟩
        · cases ok
      · cases ok
  · rintro ⟨planned,selected,checked⟩
    obtain ⟨⟨w,b,log⟩,t⟩ := out
    rw [step,planned]
    dsimp only
    change Invoked _ _ w _ _ (.constructed 1 b (.ready w.count),t) at selected
    rw [invoke_iff.mpr selected]
    exact ite_eq_left ⟨rfl,checked⟩

theorem Step.bounds {s n trial h out} (call : Step s n trial h out) :
    out.1.window.first ≤ n ∧ out.1.window.count ≤ n - out.1.window.first :=
  plan_bounded call.planned

theorem Step.copyBytes {s n trial h out} (call : Step s n trial h out) (bytes : DataViews.Bytes) :
    let hit := out.1
    Copied 0 hit.block.data hit.window.first hit.window.count bytes
      (copy 0 hit.block.data hit.window.first hit.window.count bytes) :=
  BufferSpecies.copied_invocation call.selected bytes

def extended (more : List Object) : Store :=
  ⟨initial.nodes ++ more,none⟩

theorem extended_selected (more : List Object) :
    SpeciesConstructor.Selected ops (extended more) 0 (.normal 1,extended more) :=
  SpeciesConstructor.custom (j := 1) (t := extended more)
    (get_iff.mpr rfl) (get_iff.mpr rfl) rfl

theorem Step.fresh {s n trial out more} (call : Step s n trial (extended more) out) :
    out.1.block.id = (extended more).nodes.length ∧
    out.1.block.slots = some (fixed s out.1.window.count) ∧
    out.2 = extended (more ++ [{prototype := some 2}]) := by
  obtain ⟨⟨w,b,log⟩,t⟩ := out
  have sel := call.selected
  change Invoked s n w .absent (extended more) (.constructed 1 b (.ready w.count),t) at sel
  cases sel with
  | @built _ before _ _ _ selected made _ =>
    have eq := SpeciesConstructor.unique selected (extended_selected more)
    have eq' := congrArg Prod.snd eq
    change before = extended more at eq'
    subst before
    change some (allocate (extended more) s w.count false) = some (b,t) at made
    cases made
    exact ⟨rfl,rfl,rfl⟩

theorem Step.ordered {s n trial h out hooks desired}
    (call : Step s n trial h out) (info : trial = ⟨.hooks hooks,.effects desired⟩) :
    desired = hooks.left.suffix ++ hooks.right.suffix := by
  subst trial
  have eq := call.planned
  dsimp only at eq
  rw [Slice.ordered] at eq
  have logs := congrArg Prod.snd (Option.some.inj eq)
  exact (log_observed call.checked).symm.trans logs.symm

end JsProof.Test262.BufferSlice
