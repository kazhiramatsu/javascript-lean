import FlowTypedWindowAliasMutate

/-! Ordinary own-key checks, source snapshots and two-way aliasing use
separate observations on the same pair of receiver and result IDs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAliasComposition
open TypedWindowAlias
open TypedWindow (op output post rebase)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Method Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original resultId sourceBuffer)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open ByteConversions (Column)
open Values (Datum)
variable {e : Element} {f : Factory} {w : Witness} {cut : Span} {m : Method}
  {a : Input} {q : Probe} {le added : Bool} {mem h t : Bytes} {x y : Datum}
  {xs ys zs : Column} {i : Nat}
open TypedArrayIndexComposition (own own_eq)
open TypedTransform.Projection (foo)
open TypedCtorNewComposition (expect expect_iff)

def Field (w : Witness) (le : Bool) (mem : Bytes) (d : Option Objects.Descriptor) :=
  Trace (own ⟨w,le,mem⟩ (after true) foo) () d ()

theorem field_iff {d : Option Objects.Descriptor} :
    Field w le mem d ↔ Own w le mem d := by
  rw [Field,Trace,Flow.Linear.Query.trace,own_eq,Own]

def Alias (a : Input) (q : Probe) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) (x : Datum) (ys : Column) (y : Datum) (zs : Column) :=
  let w := original a e f
  let dst := output w (window a q f) q.method
  dst.view.buffer = w.view.buffer ∧ w.view.buffer = sourceBuffer ∧ dst.id ≠ w.id ∧
    Trace (expect (ys = (a.cells.set 1 x).drop 1)) () () () ∧
    Trace (expect (zs = changes a.cells x y)) () () () ∧
    Updated w (window a q f) le a.cells (finalStore a q e f mem) x y

theorem alias_iff :
    Alias a q e f le mem x ys y zs ↔ Shared a q e f le mem x ys y zs := by
  unfold Alias
  dsimp only
  rw [expect_iff,expect_iff,updated_iff]
  exact ⟨fun ⟨b,d,i,first,second,h⟩ => ⟨b,d,i,first,second,h⟩,
    fun ok => ⟨ok.buffer,ok.unchanged,ok.distinct,ok.first,ok.second,ok.updates⟩⟩

def Compared (a : Input) (e : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (q : Probe) :=
  let w := original a e f
  let dst := output w (window a q f) q.method
  let bytes := finalStore a q e f mem
  match q with
  | .property _ b =>
    Field w le bytes (some (.fresh (num 42))) ∧ Field dst le bytes none ∧ b = false
  | .metadata xs => Shape false ∧ Reads w le bytes xs
  | .shared x ys y zs => Alias a q e f le mem x ys y zs

theorem compared_iff : Compared a e f le mem q ↔ Answered a e f le mem q := by
  cases q with
  | property => exact and_congr field_iff (and_congr field_iff Iff.rfl)
  | metadata => exact and_congr shape_iff reads_iff
  | shared => exact alias_iff

end JsProof.Test262.TypedWindowAliasComposition
