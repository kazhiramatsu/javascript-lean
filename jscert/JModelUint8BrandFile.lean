import JModelUint8Gate
import Test262Uint8Brand

/-!
Reconstruct every typed receiver visited by the admitted harness.
The branch for other elements fails before a getter can mutate the heap.
Testing Uint8Array itself instead would run that getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8BrandFile
open Test262 Objects Objects.TypedArrays
open Test262.TypedArrayFamily Test262.TypedArraySetup Test262.Uint8Brand
open Uint8Guard (optionArg fresh)
open AsyncMachine (Ends)

variable {p : Uint8Brand.Program} {e : Element} {f : Factory} {x : Objects.Value}

def Stops (p : Uint8Brand.Program) (e : Element) (f : Factory) (x : Objects.Value) :=
  let h := fresh (p.size e) p.format.options
  Uint8Guard.brand (p.env e f).slots x = false ∧
  Ends (Uint8Gate.prepare (p.env e f) p.format.method x .undef (optionArg p.format.options))
    h .typeError h

theorem stops_iff : Stops p e f x ↔ p.stops e f x :=
  and_congr_right fun _ => Uint8Gate.exact_iff

def Evidence (p : Uint8Brand.Program) :=
  p.count ≤ 4096 ∧
  (∀ f, f ∈ p.methods → ∀ e, e ∈ numeric →
    e ≠ p.skip → Built p.request e f ∧ Stops p e f Uint8Guard.target) ∧
  Stops p .uint8 .passthrough (.object 3) ∧ Stops p .uint8 .passthrough .undef

theorem evidence_iff : Evidence p ↔ Uint8Brand.Runs p := by
  unfold Uint8Brand.Runs
  rw [BufferView.iterates_iff]
  constructor
  · rintro ⟨cap,tests,a,b⟩
    refine ⟨cap,fun f hf => visits_iff.mpr (fun e he => ?_),stops_iff.mp a,stops_iff.mp b⟩
    by_cases h : e = p.skip
    · exact .skip h
    obtain ⟨built,stop⟩ := tests f hf e he h
    exact .invoke h built (stops_iff.mp stop)
  · rintro ⟨cap,tests,a,b⟩
    refine ⟨cap,fun f hf e he diff => ?_,stops_iff.mpr a,stops_iff.mpr b⟩
    obtain ⟨built,stop⟩ := (visits_iff.mp (tests f hf) e he).invoked diff
    exact ⟨built,stops_iff.mpr stop⟩

theorem totals (ok : Evidence p) :
    (p.callbacks,p.assertions) =
      match p.format with | .hex => (80,74) | .base64 => (10,11) := by
  have h := (evidence_iff.mp ok).2.1
  have v := BufferView.iterates_iff.mp h _ (BufferView.first_factory p.format.selection)
  exact sizes p (visits_iff.mp v _ uint8_mem).must_skip

theorem poisoned (n : Nat) (f : Factory) :
    let p := Uint8Brand.Program.mk .base64 n .uint8
    Ends (Uint8Gate.prepare (p.env .uint8 f) .toBase64 Uint8Guard.target .undef (.object 0))
      (fresh n .poison) (.throwValue Uint8Guard.bomb)
      {fresh n .poison with extra := Uint8Guard.State.mk (.array n none) [Uint8Guard.access]} :=
  Uint8Gate.exact_iff.mpr (if_not_skipped n f)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    Uint8Brand.Pass strict src ↔ Accepted sys s Uint8Brand.lex Uint8Brand.parse
      strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8BrandFile
