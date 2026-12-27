import Test262DataViewConversionSetup

/-! A setter is immediately followed by readback of the same span.
Previous bytes may be arbitrary. Full overwrite is enough even when
earlier iterations stored implementation-chosen NaNs. For the Uint8
alias the observed access comes from typed-array validation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConversion
open Objects DataViews
open DataViewBytes (Event)
open Values (Datum)
open ByteConversions (Encoded)

def readAccess (p : Program) (s : Site) : Prop :=
  match p.alias with
  | some name => s.world.scope.byte name 0 = some (s.access p none)
  | none =>
    Prepares (DataViewTable.slots s.world.scope.heap) (.object s.view)
      ⟨false,p.mode.format⟩ (actions .undef) s.world.scope
      (.ok (s.access p none),s.world.scope)

theorem Ready.reads (ok : Ready p s) : readAccess p s := by
  unfold readAccess
  cases alias : p.alias with
  | some name => exact (ok.shared name alias).2
  | none => exact ok.prepares none

def commit (p : Program) (s : Site) (x : Objects.Value) (y : Datum) (mem : Bytes) :
    Option Bytes := do
  let update ← (s.access p (some x)).update
  let next := update.span.write update.word mem
  let got := p.mode.format.decode ((s.access p none).span.read next)
  guard (Properties.same got (.primitive y) && p.returnedUndefined)
  return next

structure Stored (p : Program) (s : Site) (x : Objects.Value) (y : Datum)
    (mem next : Bytes) : Prop where
  entered : Prepares (DataViewTable.slots s.world.scope.heap) (.object s.view)
    ⟨true,p.mode.format⟩ (actions x) s.world.scope
    (.ok (s.access p (some x)),s.world.scope)
  reader : readAccess p s
  result : p.returnedUndefined = true
  actual : p.mode.format.decode ((s.access p none).span.read next) = .primitive y
  effect : ∃ w, (s.access p (some x)).update = some w ∧ w.Valid ∧
    (Event.wrote (s.access p (some x)) w).reply = .ok .undef ∧
    Stores w.span w.word mem next ∧
    ∀ pick, Admits pick [w] →
      p.mode.format.decode ((s.access p none).span.read (w.span.write (pick w) mem)) = .primitive y

theorem Ready.writes (ok : Ready p s) (correct : Encoded p.mode.format x y) (mem : Bytes) :
    ∃ next, commit p s x y mem = some next ∧ Stored p s x y mem next := by
  obtain ⟨word,nan,encoded,decoded⟩ := correct
  let a := s.access p (some x)
  let w : Update := ⟨a.span,p.mode.format,word,nan⟩
  have updated : (s.access p (some x)).update = some w := by
    dsimp only [Access.update,Site.access,guard,Bind.bind,Option.bind,Option.isSome]
    rw [encoded]
    rfl
  have fit : word < 256^w.span.width := (Format.encoded encoded).1
  let next := w.span.write word mem
  have same : (s.access p none).span = w.span := rfl
  have stored : Stores w.span word mem next := w.span.stores word mem
  have value : p.mode.format.decode ((s.access p none).span.read next) = .primitive y := by
    rw [same,stored.recovered,Nat.mod_eq_of_lt fit,decoded]
  refine ⟨next,?_,ok.prepares (some x),ok.reads,ok.result,value,w,updated,
    (Access.updated updated).2.2.2.1,rfl,stored,?_⟩
  · rw [commit,updated]
    dsimp only [Bind.bind,Option.bind]
    have actual := (Properties.same_iff _ _).mpr value
    change (do
      guard (Properties.same (p.mode.format.decode ((s.access p none).span.read next))
        (.primitive y) && p.returnedUndefined)
      pure next) = some next
    rw [actual,ok.result];rfl
  · intro pick allowed
    rw [same,(w.span.stores (pick w) mem).recovered]
    cases choice : w.variableNaN with
    | false =>
      have forced : pick w = word := (allowed w (.head _)).1 choice
      rw [forced,Nat.mod_eq_of_lt fit,decoded]
    | true =>
      have nanValue : p.mode.format.decode (pick w % 256^w.span.width) =
          .primitive (.number .nan) := (allowed w (.head _)).2 choice
      exact nanValue.trans (((Format.encoded encoded).2 choice).symm.trans decoded)

theorem number_value {f : ByteConversions.Field} (allowed : f ≠ .clamped)
    (seen : ByteConversions.number x = some n) (state : DataViewRange.State) :
    DataViewRange.valuePlan state (.primitive x) f.format.big =
      some (.result (.ok (ByteConversions.input f n))) := by
  have regular : f.format.big = false := by cases f <;> rfl
  rw [regular,ByteConversions.input,ite_eq_right allowed]
  cases x <;> cases seen <;> rfl

theorem big_value (z : Int) (state : DataViewRange.State) :
    DataViewRange.valuePlan state (.primitive (.big z)) Format.bigInt64.big =
      some (.result (.ok (.primitive (.big z)))) := rfl

end JsProof.Test262.DataViewConversion
