import Test262Uint8BrandTyped

/-!
The harness walks factories first, then each numeric constructor. Determine rejection and unchanged heap for every callback that actually allocates a sample. Reaching Uint8Array would call the getter and throw a distinct sentinel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Brand
open JsProof.Values JsProof.Objects JsProof.Objects.TypedArrays
open TypedArrayFamily TypedArraySetup TypedArrayStates TypedArrayInstances
open Uint8Guard (Hook Method State prepare optionArg fresh wrong_brand brand)

def numeric := Family.numeric.elements true

def Program.methods (p : Program) := p.format.selection.sources
def Program.callbacks (p : Program) := p.methods.length * numeric.length
def Program.assertions (p : Program) :=
  p.methods.length * (numeric.filter (fun e => decide (e ≠ p.skip))).length + 2

theorem sizes (p : Program) (skip : p.skip = .uint8) :
    (p.callbacks,p.assertions) =
      match p.format with | .hex => (80,74) | .base64 => (10,11) := by
  obtain ⟨m,n,k⟩ := p
  change k = .uint8 at skip
  subst k
  cases m <;> rfl

inductive Callback (p : Program) (f : Factory) (e : Element) : Prop where
  | skip : e = p.skip → Callback p f e
  | invoke : e ≠ p.skip → Built p.request e f → p.stops e f Uint8Guard.target → Callback p f e

theorem Callback.invoked {p f e} (ok : Callback p f e) (different : e ≠ p.skip) :
    Built p.request e f ∧ p.stops e f Uint8Guard.target := by
  cases ok with
  | skip eq => exact False.elim (different eq)
  | invoke _ built hit => exact ⟨built,hit⟩

theorem Callback.must_skip {p f} (ok : Callback p f .uint8) : p.skip = .uint8 := by
  cases ok with
  | skip eq => exact eq.symm
  | invoke _ _ hit => exact False.elim ((incompatible_iff ..).mp hit rfl)

theorem callback {p f} (e : Element) (cap : p.count ≤ 4096) (skip : p.skip = .uint8)
    (selected : f ∈ p.methods) : Callback p f e := by
  by_cases same : e = p.skip
  · exact .skip same
  rw [skip] at same
  have legal : p.request.ok e = true := by
    change (decide (p.count ≤ 4096) && true) = true
    rw [decide_eq_true cap];rfl
  refine .invoke (fun eq => same (eq.trans skip)) (built (flags := BufferView.flags) legal ?_) ((incompatible_iff ..).mpr same)
  exact BufferView.Mode.selected (m := p.format.selection) selected

def Runs (p : Program) : Prop :=
  p.count ≤ 4096 ∧
  BufferView.Iterates (fun f => Visits (Callback p f) numeric) p.methods ∧
  p.stops .uint8 .passthrough (.object 3) ∧ p.stops .uint8 .passthrough .undef

def approved (p : Program) := decide (p.count ≤ 4096 ∧ p.skip = .uint8)

theorem uint8_mem : Element.uint8 ∈ numeric := by decide

theorem approved_iff : approved p = true ↔ Runs p := by
  unfold approved Runs
  rw [decide_eq_true_iff, BufferView.iterates_iff]
  constructor
  · rintro ⟨cap,skip⟩
    exact ⟨cap, fun f member => visits_iff.mpr (fun e _ => callback e cap skip member),
      ordinary_array .., unbound ..⟩
  · rintro ⟨cap,seen,_⟩
    have visit := seen _ (BufferView.first_factory p.format.selection)
    exact ⟨cap,(visits_iff.mp visit _ uint8_mem).must_skip⟩

theorem Runs.effects {p} (ok : Runs p) (member : f ∈ p.methods) (inFamily : e ∈ numeric)
    (tested : e ≠ Element.uint8) :
    Built p.request e f ∧
    prepare (p.env e f) p.format.method Uint8Guard.target .undef (optionArg p.format.options)
      (fresh (p.size e) p.format.options) = some (.typeError,fresh (p.size e) p.format.options) := by
  have skip := (of_decide_eq_true (approved_iff.mpr ok)).2
  have visit := BufferView.iterates_iff.mp ok.2.1 f member
  obtain ⟨built,_,result⟩ := (visits_iff.mp visit e inFamily).invoked
    (fun h => tested (h.trans skip))
  exact ⟨built,result⟩

theorem if_not_skipped (n : Nat) (f : Factory) :
    let p := Program.mk .base64 n .uint8
    prepare (p.env .uint8 f) .toBase64 Uint8Guard.target .undef (.object 0) (fresh n .poison) =
      some (.throwValue Uint8Guard.bomb,
        {fresh n .poison with extra := State.mk (.array n none) [Uint8Guard.access]}) := by rfl

end JsProof.Test262.Uint8Brand
