import Test262BufferWindowHook
import ObjectBufferSliceSpecies
import Test262NumberText

/-!
The outer mutable slice calls @@species after coercion. Its result is immutable, so the ordinary copy never starts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

namespace Custom

/-- Object 3 is the custom constructor object. Its own @@species data
property points at constructor 4. Neither assignment overwrites the getter
on the intrinsic ArrayBuffer constructor. -/
def install : Option Slice.Store := do
  let h ← Slice.put .speciesKey (.object 4) Slice.initial
  Slice.put .constructorKey (.object 3) h

def configured : Slice.Store := install.getD Slice.initial

theorem configured_species :
    (∃ h, Slice.Wrote .speciesKey (.object 4) Slice.initial h ∧
      Slice.Wrote .constructorKey (.object 3) h configured) ∧
    SpeciesConstructor.Selected Slice.ops configured 0 (.normal 4,configured) := by
  refine ⟨⟨(Slice.put .speciesKey (.object 4) Slice.initial).getD Slice.initial,
    Slice.put_iff.mp rfl,Slice.put_iff.mp rfl⟩,SpeciesConstructor.run_iff.mp rfl⟩

def label (k : Nat) : Option Text := do
  let digits ← NumberText.render (.ofNat k)
  return GeneratorMeta.ascii "Symbol.species(" ++ digits ++ [41]

def argument (a z : Nat) : Slice.Args :=
  ⟨⟨[0],.ofNat a⟩,⟨[1],.ofNat z⟩⟩

/-- After argument conversion the custom constructor returns the result of
sliceToImmutable() on the original receiver, ignoring its length argument.
The ordinary slice gate rejects that result at step 14. -/
def invoke (n : Nat) (args : Slice.Arguments) : Option (Text × Text) := do
  let (w,trace) ← Slice.plan n args
  let (.normal 4,_) ← SpeciesConstructor.run Slice.ops configured 0 | none
  let name ← label w.count
  let (.ok result,_,_) ← slice (Lock.receiver n none) omitted omitted () | none
  let b := target result
  guard (Slice.startGate false (some b.slots) = none)
  guard b.immutable
  return (trace,name)

structure Rejected (n : Nat) (args : Slice.Arguments) (trace name : Text) : Prop where
  order : ∃ w, Slice.plan n args = some (w,trace) ∧ label w.count = some name
  selected : SpeciesConstructor.Selected Slice.ops configured 0 (.normal 4,configured)
  inner : Sliced (Lock.receiver n none) omitted omitted ()
    (.ok ⟨0,n⟩,Lock.receiver n none,())
  valid : Slice.startGate false (some (target ⟨0,n⟩).slots) = none
  locked : (target ⟨0,n⟩).immutable = true

theorem invoke_iff :
    invoke n args = some (trace,name) ↔ Rejected n args trace name := by
  have chosen := configured_species.2
  have inside : slice (Lock.receiver n none) omitted omitted () =
      some (.ok ⟨0,n⟩,Lock.receiver n none,()) := full n none false ()
  constructor
  · intro ok
    obtain ⟨⟨w,log⟩,plan,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨p,set,ok⟩ := GeneratorMeta.unpack ok
    rw [SpeciesConstructor.run_iff.mpr chosen] at set
    cases set
    obtain ⟨s,tag,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨p,inner,ok⟩ := GeneratorMeta.unpack ok
    rw [inside] at inner
    cases inner
    cases ok
    exact ⟨⟨w,plan,tag⟩,chosen,slice_iff.mp inside,rfl,rfl⟩
  · rintro ⟨⟨w,plan,tag⟩,_,_,_,_⟩
    apply GeneratorMeta.repack plan
    apply GeneratorMeta.repack (SpeciesConstructor.run_iff.mpr chosen)
    apply GeneratorMeta.repack tag
    apply GeneratorMeta.repack inside
    rfl

theorem rejected_pair {n a z trace name}
    (ran : Rejected n (.hooks (argument a z)) trace name) :
    trace = [0,1] ∧ label (Slice.interval n (.ofNat a) (some (.ofNat z))).count = some name := by
  obtain ⟨w,plan,tag⟩ := ran.order
  rw [Slice.ordered] at plan
  cases plan
  exact ⟨rfl,tag⟩

end Custom

end JsProof.Test262.BufferWindow
