import Test262TemporalLunarDeltaEntries
import Test262TemporalLunarDeltaCalls

/-!
Check own data reads for all three bindings, the properties used in
Duration.from, and the fields copied by spread. The helper must compare
two distinct Duration instances with exactly the same ten fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl

def allRead {S : Type} (h : Heap S) (i : ObjectId) (fs : Enumerate.Fields) :=
  ∀ entry ∈ fs, IntrinsicOwn.Reads h i (.string entry.1) entry.2

variable {S : Type} {w t : World S} {p : Params} {r : Host} {fn i : ObjectId} {x : Row}
  {h : Heap S} {back : Bool}

theorem readAll {fs : Enumerate.Fields} (node : h.node i = some (bag r fs))
    (ok : TagOrder.ordinary fs) : allRead h i fs := by
  intro entry mem
  exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node
    ((TagOrder.keys (some r.objectProto) ok).2 entry mem)

theorem pointersOK (i : ObjectId) : TagOrder.ordinary (pointers i) := by
  exact show TagOrder.ordinary (pointers 0) from by decide

structure Bindings (h : Heap S) (x : Row) (i : ObjectId) : Prop where
  nested : allRead h (i+3) (pointers i)
  convert : allRead h i (durationFields x.amount)
  spread : allRead h (i+2) (dateFields x.start)
  unit : Options.unitName (key x) = some x.largest

theorem destructure (here : Here r h x i) (ok : room x) : Bindings h x i := by
  rw [room,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨readAll here.tuple (pointersOK i),readAll here.duration ok.1.1.1,
    readAll here.start ok.1.2,eq_of_beq ok.2⟩

def arguments (x : Row) := x.amount.duration.fields.map Literal.integer

def checkRow (p : Params) (back : Bool) (x : Row) :=
  room x && testRow p back x &&
    TemporalHelpers.check (.duration x.amount.duration) .duration (arguments x)

structure Comparison (strict : Bool) (r : Host) (fn : ObjectId) (p : Params) (back : Bool)
    (x : Row) (w t : World S) : Prop where
  values : ∃ i j u,
    Constructs strict r fn p back x w i u ∧
    TemporalBuiltin.Resolved strict u.heap r.root (r.member back)
      (.method p.kind.family.name true (TemporalDistance.method back)) ∧
    NewSpan r.prior x.amount u j t ∧ i ≠ j ∧
    Span r.prior x.amount t i ∧ Span r.prior x.amount t j
  comparison : TemporalHelpers.Matches (.duration x.amount.duration) .duration (arguments x)
  kept : w.extendsHeap t

theorem compare (strict : Bool) (live : Live r fn p w) (ok : checkRow p back x) :
    ∃ t, Comparison strict r fn p back x w t := by
  rw [checkRow,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨a,b,proof⟩ := calculated ok.1.2
  obtain ⟨i,u,built,ex,span⟩ := construct strict live proof
  have valid := proof.duration
  rw [Amount.allowed,Bool.and_eq_true] at valid
  obtain ⟨j,t,made⟩ := newSpan r.prior u valid.1
  have fresh : i ≠ j := by
    intro eq
    have old := span.node
    rw [eq,made.created.2.1] at old
    cases old
  exact ⟨t,⟨i,j,u,built,(live.keep ex).methods.resolved strict back,made,
    fresh,span.keep made.kept,made.span⟩,TemporalHelpers.matches_check ok.2,World.append ex made.kept⟩

end JsProof.Test262.TemporalLunarDelta
