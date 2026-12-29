import ObjectDateZonePattern
import Test262DatePatternStore

/-! A successful unflagged search creates a fresh result array.
The literal's lastIndex and the inherited exec method are retained,
so the next display can be matched with the same receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DatePatternMatch
open Objects
open RegExpCursor (Context)
open StringScripts (World)
open RegExpSteps (ops)
open Values (Text)

def base := ((RegExpCursor.initial).node StringFlags.prototype).getD {}

structure Ready (rx : Context) (h : World) : Prop where
  own : h.node rx.id = some StringFlags.literal
  proto : h.node StringFlags.prototype = some base

theorem ready (pattern : RegExpSyntax.Literal) :
    let (rx,h) := RegExpCursor.create pattern RegExpCursor.initial
    Ready rx h := ⟨(RegExpCursor.allocated pattern RegExpCursor.initial).2.1,rfl⟩

theorem Ready.lookup (ok : Ready rx h) : (RegExpCursor.Method.exec.lookup rx.id).Read h :=
  ⟨_,Search.parent ok.own rfl rfl (.own ok.proto rfl),Objects.Read.data⟩

theorem Ready.last (ok : Ready rx h) :
    Get ops.getter h rx.id RegExpExec.lastKey (.object rx.id) ops.fuel
      (.normal (.primitive (.number .posZero)),h) :=
  ⟨_,Search.own ok.own rfl,Objects.Read.data⟩

theorem completed {rx : Context} {h : World} {s : Text} (pre : Ready rx h)
    (repr : Text.Representable s) (yes : Dates.ZonePattern.Accepted rx.code s) :
    ∃ u, DatePattern.Observed rx h s (.matchResult true) u ∧ Ready rx u := by
  obtain ⟨hit,found⟩ := yes.selected .posZero
  let array := RegExpCore.array ops.arrayPrototype s rx.code.captures hit
  let u := (h.allocate array).2
  have supported : RegExpCore.supported rx.code s = true := by
    rw [RegExpCore.supported,Bool.and_eq_true]
    exact ⟨decide_eq_true ⟨repr.2,yes.small⟩,by rw [yes.plain]; rfl⟩
  have result : RegExpCore.Committed ops rx.code s rx.id (some hit) h
      (.normal (some h.nodes.length),u) := by
    rw [RegExpCore.Committed,ite_eq_right (by rw [yes.stationary]; intro eq; cases eq)]
    exact (RegExpCore.materialize_iff yes.small).mp rfl
  have ran : RegExpCore.Executed ops rx.code h rx.id s (.normal (some h.nodes.length),u) :=
    ⟨supported,.normal pre.last (.normal
      (a := .posZero) (t := h) (Strings.coerce_iff.mp rfl)
      ⟨_,RegExpCore.seek_iff.mp found,result⟩)⟩
  refine ⟨u,?_,Heap.allocate_preserves pre.own array,Heap.allocate_preserves pre.proto array⟩
  apply DatePattern.Observed.exec (v := .object h.nodes.length) _ rfl
  refine ⟨pre.lookup,_,_,rfl,?_⟩
  have text : Strings.Coerced ops.strings h (.primitive (.text s)) .string
      ops.strings.codec.asText (.normal s,h) := by
    apply Strings.coerce_iff.mp
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun result => (result,h)) = some (.normal s,h)
    rw [ite_eq_left (Strings.allowed_iff.mpr repr)]
    rfl
  exact Outcome.Follows.normal (a := some h.nodes.length) (t := u)
    (.normal (a := s) (t := h) text ran) rfl

end JsProof.Test262.DatePatternMatch
