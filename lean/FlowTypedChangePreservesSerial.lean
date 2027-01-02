import FlowTypedChangePreservesMemory

/-! Calls share the exact receiver bytes. For each permitted encoding
of this call's result, pass the resulting memory to all later calls,
including immediately after the discarded first result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreservesComposition
open TypedChangePreserves
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Encoding Admits)
open Objects.DataViews.Fresh (commit)
open TypedChange (Action Row)
open TypedChangeComposition (Opened opened_iff Body body_iff)
open ByteConversions (Column)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le : Bool} {xs : Column}
  {ops : List Action} {s t : Bytes} {log : Objects.DataViews.History}
  {a : Snapshot} {r : Row} {pick : Encoding} {p : TypedChangePreserves.Program}

def Open (xs : Column) (e : Element) (f : Factory) (op : Action) :=
  let req := ((source xs).sample e).request
  Opened op (req.layout e f) (req.capacity e)

theorem open_iff {op : Action} : Open xs e f op ↔ Call xs e f op := opened_iff

def Walk (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Bytes → List Action → Prop
  | mem,[] => TypedStorage.Image (snapshot xs e f le mem) xs
  | mem,op::ops =>
    let a := snapshot xs e f le mem
    let step := row xs op
    Open xs e f op ∧ TypedStorage.Image a xs ∧ TypedSameType.Independent a.record xs.length ∧
    ∃ log, TypedStorage.Copied e xs.length le step.expected step.expected log ∧ Body step a log ∧
      ∀ pick, Admits pick log → ∃ post, Updated step a log pick post ∧ Walk xs e f le post ops

theorem walk_iff : Walk xs e f le s ops ↔ Serial xs e f le s ops := by
  induction ops generalizing s with
  | nil =>
    rw [Walk,TypedStorage.image_iff]
    constructor
    · exact fun ok => .done ok
    · intro old; cases old with | done seen => exact seen
  | cons op ops ih =>
    rw [Walk]
    dsimp only
    constructor
    · rintro ⟨method,image,free,log,stored,body,all⟩
      refine .more (open_iff.mp method) (TypedStorage.image_iff.mp image) free
        (TypedStorage.copied_iff.mp stored) (body_iff.mp body) ?_ ?_
      · intro pick adm
        obtain ⟨_,updated,_⟩ := all pick adm
        exact (updated_iff.mp updated).2
      · intro pick adm
        obtain ⟨post,updated,later⟩ := all pick adm
        rw [(updated_iff.mp updated).1] at later
        exact ih.mp later
    · intro old
      cases old with
      | more method image free stored body frame after =>
        exact ⟨open_iff.mpr method,TypedStorage.image_iff.mpr image,free,_,
          TypedStorage.copied_iff.mpr stored,body_iff.mpr body,fun pick adm =>
            ⟨_,updated_iff.mpr ⟨rfl,frame pick adm⟩,ih.mpr (after pick adm)⟩⟩

end JsProof.Test262.TypedChangePreservesComposition
