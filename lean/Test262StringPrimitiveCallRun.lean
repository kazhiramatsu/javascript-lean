import Test262StringCalls

/-! Closed position and search comparisons. A projected Number
constructor exposes its immutable NaN data property. Array literals
of two or more elements may reuse the array construction path because
the one-Number length overload is unreachable. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

namespace JsProof.Test262.StringPrimitiveCall
open Objects
open Values (Datum)
open StringScripts (World getter)
open PrimitiveHome (key)

def nanKey := key "NaN"
def constructorNode : Object :=
  ({} : Object).put nanKey (.data (.primitive (.number .nan)) false false false)

def constant :=
  StringScripts.lookup (StringCalls.initial.allocate constructorNode).2
    (StringCalls.initial.allocate constructorNode).1 nanKey

def ExpectedConstant :=
  let (i,h) := StringCalls.initial.allocate constructorNode
  h.node i = some constructorNode ∧
    constructorNode.own nanKey = some (Descriptor.data (.primitive (.number .nan)) false false false) ∧
    Get getter h i nanKey (.object i) 3 (.normal (.primitive (.number .nan)),h)

theorem number_nan : ExpectedConstant := by
  exact ⟨Heap.node_allocate _ _,Object.own_put {} _ _,get_iff.mpr rfl⟩

theorem zero_positions (point : Strings.Point) (s : Values.Text) :
    (Strings.Position.one point).after [] s .nan =
      .done (point.answer s (.natural 0)) ∧
    (Strings.Position.one point).after [] s .posZero =
      .done (point.answer s (.natural 0)) ∧
    (Strings.Position.one point).after [] s .negZero =
      .done (point.answer s (.natural 0)) := ⟨rfl,rfl,rfl⟩

def array : List Datum → StringCalls.Input
  | [] => .plain (.simple (.array none))
  | [d] => .plain (.simple (.array (some d)))
  | xs => .list xs

def notes (xs : List Datum) (t : World) (i : ObjectId) : World :=
  match xs with
  | [] | [_] => {t with extra.arrays := (i,xs.head?) :: t.extra.arrays}
  | _ => t

theorem array_literal (xs : List Datum) (h : World) :
    (array xs).eval h = do
      let o ← Arrays.literal (some 1) ((xs.map Objects.Value.primitive).map some)
      let (i,t) := h.allocate o
      return (.object i,notes xs t i) := by
  cases xs with
  | nil => rfl
  | cons d tail =>
    cases tail with
    | nil => rfl
    | cons e rest =>
      have other : ¬ Arrays.numeric (((d :: e :: rest).map Objects.Value.primitive)) := by
        rintro ⟨n,eq⟩
        cases eq
      change StringCalls.array (d :: e :: rest) h = _
      rw [StringCalls.array,Arrays.construct_items other]
      rfl

abbrev Program := StringCalls.Program
abbrev check := StringCalls.check
def Verified (p : Program) := ExpectedConstant ∧ StringCalls.Verified p

theorem verified {p : Program} (ok : check p = true) : Verified p :=
  ⟨number_nan,StringCalls.verified ok⟩

end JsProof.Test262.StringPrimitiveCall
