import Test262TypedSliceDetachSyntax

/-!
The constructor layout is kept intact when moving a local view to the
two-buffer heap. The byte length is live at allocation, including for
zero-length buffers and resizable length-tracking arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)

def image (id buf : Nat) (q : Request) (e : Element) (f : Factory) : Witness :=
  ⟨id, { (q.layout e f).view with buffer := buf }, .live (q.capacity e)⟩

def sample (a : Task) := image 0 sourceBuffer a.run.source
def result (a : Task) (e : Element) := image resultId outputBuffer a.target (a.hook.kind e)

theorem valid_source (s : Scenario) (e : Element) : s.source.ok e = true := by
  cases s <;> rfl

theorem valid_target (a : Task) (e : Element) : a.target.ok e = true := by
  obtain ⟨s,h⟩ := a
  cases h <;> cases s <;> rfl

theorem ready (a : Task) (e : Element) {f : Factory} {flags : Features}
    (hit : f ∈ TypedArraySetup.factories .mutable flags) :
    Built a.run.source e f ∧ Built a.target (a.hook.kind e) f := by
  refine ⟨TypedArraySetup.built (valid_source _ _) (flags:=flags) hit,
    TypedArraySetup.built (valid_target _ _) (flags:=flags) ?_⟩
  obtain ⟨s,h⟩ := a
  cases h <;> exact hit

theorem via (n : Nat) (e : Element) (f : Factory) (ok : (Request.via n).ok e = true)
    (id buf : Nat) : (image id buf (.via n) e f).length = some n := by
  have fits : (image id buf (.via n) e f).view.Fits (n*e.bytes) :=
    TypedArraySetup.in_bounds ok f
  refine (TypedArrays.live_length (i:=id) fits).trans ?_
  change some ((if TypedArraySetup.tracks f then none else some n).getD
    ((n*e.bytes - 0) / e.bytes)) = _
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  cases TypedArraySetup.tracks f <;> rfl

theorem sample_size (a : Task) (e : Element) (f : Factory) :
    (sample a e f).length = some a.run.size :=
  via _ _ _ (valid_source _ _) _ _

theorem result_size (a : Task) (e : Element) (f : Factory) :
    (result a e f).length = some a.run.span.count := by
  obtain ⟨s,h⟩ := a
  cases h with
  | same => exact via _ _ _ (valid_target ⟨s,.same⟩ e) _ _
  | _ => exact TypedSpeciesDefault.fresh_length _ _

set_option exponentiation.threshold 4096 in
theorem arguments (a : Task) (e : Element) (f : Factory) :
    TypedArrays.Window.Prepared (TypedWindow.ops .absent) (sample a e f) a.run.request
      TypedWindow.initial (.normal a.run.span,TypedWindow.initial) := by
  refine .convert (n:=a.run.size)
    (TypedArrays.Window.ordinary_length _ (sample_size a e f)) ?_
  obtain ⟨s,h⟩ := a
  cases s <;> exact TypedArrays.Window.converted_iff.mp rfl

theorem invalidated (a : Task) (e : Element) (f : Factory) :
    Detached ((if a.hook = .result then a.target else a.run.source).layout
      (if a.hook = .result then a.hook.kind e else e) f)
      (if a.hook = .result then a.target.capacity (a.hook.kind e)
       else a.run.source.capacity e) :=
  TypedArraySetup.detach _ _
end JsProof.Test262.TypedSliceDetach
