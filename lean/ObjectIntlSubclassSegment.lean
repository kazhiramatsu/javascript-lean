import ObjectIntlSubclassSpread
import ObjectIntlEmptyOptionsSpread

/-!
The source stored by a Segments object retains the actual receiver id.
The map output depends on the stable locale, granularity and input, and
has no dependence on the receiver's own marker or instance identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Options (ascii field)
open Values (Text)

def conversion (h : Memory) (v : Value) := Strings.toText Options.Range.ops h v

def split (h : Memory) (self : Value) (value : Value) :=
  Segments.segment 10 (brands .segmenter false) self value h conversion

def target : FunctionDispatch.Invoke Unit := fun h i self args => do
  guard (i = 4)
  let [v] := args | none
  let seen ← split h self v
  return Outcome.map Prod.fst seen

def next := (segment.allocate {prototype:=some 10}).2

structure Segmented (i : ObjectId) (p : Partition) : Prop where
  methods : Methods .segmenter false i
  direct : ∀ r, Invocation.invoke (invoke target r) segment (.object i)
      (field "segment") [text "Hello"] = some (.normal (.object 11),next)
  indirect : forward target .segmenter segment (.object i) [text "Hello"] =
      some (.normal (.object 11),next)
  source : ∃ payload, split segment (.object i) (text "Hello") =
    some (.normal (.object 11,payload),next) ∧
    Segments.brand payload (.object 11) = some ⟨i,hello⟩
  contents : Spread next p

theorem segmented (i : ObjectId) (p : Partition) (live : i = 9 ∨ i = 8) :
    Segmented i p := by
  have seen := methods .segmenter false i (live.imp (fun e => e) (fun e => ⟨rfl,e⟩))
  have conv : conversion segment (text "Hello") = some (.normal hello,segment) := rfl
  have made := Segments.created 10 seen.qualified conv
  let slots := Segments.stored 11 ⟨i,hello⟩
  have projected : split segment (.object i) (text "Hello") =
      some (.normal (.object 11,slots),next) := made.1
  have run : target segment 4 (.object i) [text "Hello"] =
      some (.normal (.object 11),next) := by
    change (split segment (.object i) (text "Hello")).bind
      (fun result => some (Outcome.map Prod.fst result)) = _
    rw [projected]
    rfl
  exact ⟨seen,fun r => (seen.direct target r _).trans run,(seen.indirect target _).trans run,
    ⟨slots,projected,made.2.2⟩,spread _ _⟩

structure SegmentComparison : Prop where
  allocation : Constructed .segmenter false
  options : ∀ d, EmptyOptions.Prepared .segmenter (start "segment") d
  links : SegmentsClass
  agrees : ∀ partition, Segmented 9 partition ∧ Segmented 8 partition

theorem segmentComparison : SegmentComparison :=
  ⟨constructed _ _,fun _ => EmptyOptions.prepared _ _ _,segmentClass,
    fun p => ⟨segmented _ p (.inl rfl),segmented _ p (.inr rfl)⟩⟩

end JsProof.Objects.Intl.Subclass
