import FlowTemporalTypesBags

/-!
Link each operand expression to its conversion. Branded differences
copy an operand after checking the internal slot. A branded conversion
from an existing instance and a UTC zone spelling need no copy.
The range-error case is justified by an ISO rejection or by the
impossibility of a valid clock with the supplied hour and minute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict given : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

open TemporalInvalidComposition (ready ready_iff prior prior_iff test_step)
variable {raw : Values.Text} {src : TemporalConstruct.Input}

def branded (r : TemporalInvalid.Realm) (s : Site) (src : TemporalConstruct.Input)
    (i : ObjectId) : Code S Stage :=
  if difference s.op then
    seq (ensure (decide (src.family = s.family)))
      (seq (ready r s.family i) (seq (prior r i false) (.done .proceed)))
  else
    seq (ensure (decide (s.op = .fromString)))
      (seq (ensure (fromBranded s.family src.family))
        (seq (ready r src.family i) (.done .proceed)))

theorem branded_iff (fresh : TemporalInvalid.New r w src i u) :
    Runs sys (branded r s src i) u out v ↔
      Operands r s w (.instanceArg src) [.object i] u out v := by
  constructor
  · intro ran
    rw [branded] at ran
    split at ran
    next diff =>
      obtain ⟨same,more⟩ := test_step.mp ran
      obtain ⟨_,check,tail⟩ := seq_iff.mp more
      obtain ⟨held,rfl⟩ := ready_iff.mp check
      obtain ⟨_,copy,done⟩ := seq_iff.mp tail
      cases done
      exact .diff diff (of_decide_eq_true same) fresh held ((prior_iff held).mp copy)
    next =>
      obtain ⟨op,rest⟩ := test_step.mp ran
      obtain ⟨kind,more⟩ := test_step.mp rest
      obtain ⟨_,check,done⟩ := seq_iff.mp more
      cases done
      obtain ⟨held,rfl⟩ := ready_iff.mp check
      exact .fromSlot (of_decide_eq_true op) kind fresh held
  · intro run
    cases run with
    | diff diff same _ held copy =>
      rw [branded,ite_eq_left diff]
      exact test_step.mpr ⟨decide_eq_true same,seq_iff.mpr ⟨_,ready_iff.mpr ⟨held,rfl⟩,
        seq_iff.mpr ⟨_,(prior_iff held).mpr copy,.done⟩⟩⟩
    | fromSlot op kind _ held =>
      have no : difference s.op ≠ true := by rw [op]; decide
      rw [branded,ite_eq_right no]
      exact test_step.mpr ⟨decide_eq_true op,test_step.mpr ⟨kind,
        seq_iff.mpr ⟨_,ready_iff.mpr ⟨held,rfl⟩,.done⟩⟩⟩

def text (s : Site) (raw : Values.Text) : Code S Stage :=
  if s.op = .fromString then seq (ensure (invalid s raw)) (.done .range)
  else seq (ensure (decide (s.op = .toZonedDateTime ∧ s.family = .dateTime ∧
    raw = ascii "UTC"))) (.done .proceed)

theorem text_iff : Runs sys (text s raw) w out v ↔
    Operands r s w (.text raw) [.primitive (.text raw)] w out v := by
  constructor
  · intro run
    rw [text] at run
    split at run
    next op =>
      obtain ⟨bad,done⟩ := test_step.mp run
      cases done
      exact .iso op (rejected_iff.mp bad)
    next =>
      obtain ⟨ok,done⟩ := test_step.mp run
      obtain ⟨op,kind,rfl⟩ := of_decide_eq_true ok
      cases done
      exact .utc op kind
  · intro op
    cases op with
    | iso isFrom rejected =>
      rw [text,ite_eq_left isFrom]
      exact test_step.mpr ⟨rejected_iff.mpr rejected,.done⟩
    | utc zone kind =>
      have no : s.op ≠ .fromString := by rw [zone]; decide
      rw [text,ite_eq_right no]
      exact test_step.mpr ⟨decide_eq_true ⟨zone,kind,rfl⟩,.done⟩

def conversion (r : TemporalInvalid.Realm) (s : Site) : Form → List V → Code S Stage
  | .none,[] => seq (ensure (single s.op)) (.done .proceed)
  | .instanceArg src,[.object i] => branded r s src i
  | .text raw,_ => text s raw
  | .fields xs,[.object i] => bag r s xs i
  | .pair xs ys,[.object i,.object j] => pair r s xs ys i j
  | _,_ => .blocked "unexpected Temporal operand list"

theorem conversion_iff (before : Runs sys (arguments r form) w args u) :
    Runs sys (conversion r s form args) u out v ↔ Operands r s w form args u out v := by
  cases form with
  | none =>
    cases before
    rw [conversion,test_step]
    constructor
    · rintro ⟨one,done⟩; cases done; exact .bare one
    · intro op; cases op with | bare one => exact ⟨one,.done⟩
  | instanceArg =>
    obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp before
    cases done
    exact branded_iff (TemporalInvalidComposition.construct_iff.mp made)
  | text => cases before; exact text_iff
  | fields =>
    obtain ⟨_,_,made,done⟩ := Runs.bind_iff.mp before
    cases done
    exact bag_iff (TemporalFields.build_iff.mp made)
  | pair =>
    obtain ⟨_,_,_,rfl,left,right⟩ := allocated_pair before
    exact pair_iff left right

end JsProof.Test262.TemporalTypesComposition
