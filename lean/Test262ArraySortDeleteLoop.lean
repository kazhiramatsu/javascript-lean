import Test262ArraySortDeleteView

/-!
Successful allocation and resize are explicit host conditions.
A real zero-length, maximum-256 block is probed at lengths two and
one and then threads through both constructors. Width arithmetic uses
the same Number evaluator as the comparator. Both byte orders work.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Image owner extent span)
open IteratorResizeEdit (unpackCells memory)
open TypedSortResize (full writes Writes numbers)
open IteratorResizeCallback (cells)
open ForOf.Resize (scalar conversion load)
open Assign (indexKey lengthKey)
open ArraySortPair (data)
open TypedArrays.Order (Query)
namespace View
set_option exponentiation.threshold 4096
open Compound.ArithmeticNumber (product)
def made : Block := ⟨0,256,zeros⟩
def trial := resized 0 made 2
def probed := resized 0 trial 1

structure Probe : Prop where
  two : Resize 0 made 2 true (true,trial)
  one : Resize 0 trial 1 true (true,probed)
  measured : (Number.ofNat probed.size).strictEqual (.ofNat 1) = true

theorem probe : Probe :=
  ⟨.transferred (by decide),.transferred (by decide),rfl⟩

structure Width (e : Element) : Prop where
  ordinary : (format e).big = false
  first : product (.ofNat e.bytes) (.ofNat 2) = some (.ofNat (2*e.bytes))
  second : product (.ofNat e.bytes) (.ofNat 4) = some (.ofNat (4*e.bytes))
  initialization : conversion e 2 = data 2 ∧ conversion e 1 = data 1
  values : scalar e 2 = .number (.ofNat 2) ∧ scalar e 1 = .number (.ofNat 1)
  construction : (full.view e).offset % e.bytes = 0 ∧ (full.view e).Fits (2*e.bytes)

theorem width {e} (kind : Supported e) : Width e := by
  rcases kind with rfl|rfl
  all_goals exact ⟨rfl,by kernel_rfl,by kernel_rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    IteratorResize.construct (by decide) _⟩

structure Round (e : Element) (le : Bool) (qs : List Query) (up : Bool)
    (a z : Block) : Prop where
  kind : Supported e
  arithmetic : Width e
  resized : Resize 0 a (2*e.bytes) true (true,Resizable.resized 0 a (2*e.bytes))
  phases : ∃ b : Block, Seed e le (Resizable.resized 0 a (2*e.bytes)).data b.data ∧
    Current e le before b ∧ Sorted e le b qs up z
  maximum : z.maximum = a.maximum
  proof : Visible e le up z

theorem run {e : Element} {qs : List Query} (le up : Bool)
    (kind : Supported e) (legal : Schedule qs) {a : Block} (cap : a.maximum = 256) :
    ∃ z, Round e le qs up a z := by
  have bound : 2*e.bytes ≤ a.maximum := by
    rw [cap]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (fits _)
  obtain ⟨k,seed,begin⟩ := overwritten e le (resized 0 a (2*e.bytes)).data
  obtain ⟨z,done⟩ := sorted kind begin legal up
  exact ⟨z,kind,width kind,.transferred bound,⟨_,seed,begin,done⟩,
    done.result.maximum.trans cap.symm,done.observed⟩

def Both :=
  Probe ∧ ∀ (le up8 up32 : Bool) (qs rs : List Query), Schedule qs → Schedule rs →
    ∃ intermediate last, Round .uint8 le qs up8 probed intermediate ∧
      Round .uint32 le rs up32 intermediate last

theorem both : Both := by
  refine ⟨probe,?_⟩
  intro le up8 up32 qs rs yes same
  obtain ⟨next,one⟩ := run le up8 (e:=.uint8) (.inl rfl) yes (a:=probed) rfl
  obtain ⟨last,two⟩ := run le up32 (e:=.uint32) (.inr rfl) same one.maximum
  exact ⟨next,last,one,two⟩


end View
end JsProof.Test262.ArraySortDelete
