import Test262DateJSONResultPlain
import Test262DateFields
import Test262Assert

set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.DateJSONResult
open Objects Objects.Dates
open GeneratorMeta (V key)
open Values (Text)

structure Program where
  input : DateFields.Term
  returned : Reference
  expected : Reference
  deriving Lean.ToExpr

def successful : ISO.Result → Bool
  | .normal _ => true
  | _ => false

def check (p : Program) :=
  decide (p.returned = p.expected) && (DateFields.number p.input).any fun x =>
    (ISO.render (TimeClip.run x)).any successful

def Reads (n : Int) (k : Key) (i : ObjectId) :=
  DateJSONRealm.realm.calls i = true ∧ ∀ call, Get call (stamp n).heap 22 k receiver 2
    (.normal (.object i),(stamp n).heap)

def Verified (p : Program) :=
  ∃ x n s, DateFields.Numbered p.input x ∧ TimeClip.Clips x (.finite n) ∧
    DateRealm.Created DateJSONRealm.realm start (.finite n) 22 (stamp n) ∧
    Reads n (key "toJSON") 11 ∧ Reads n (.symbol DateHintRealm.symbol) 9 ∧
    Reads n (key "valueOf") 18 ∧
    ToPrimitive.Steps (ordinaryOps n) (stamp n).heap hint receiver
      (.normal (.primitive (.number (.ofInt n))),(stamp n).heap) ∧
    ToJSON.Steps (dateOps n) (stamp n).heap receiver (.normal (result s),(stamp n).heap) ∧
    Reads n ToJSON.isoKey 17 ∧ ISO.Steps (stamp n) receiver (.normal s) ∧
    Harness.same (.text s) (.text s) = true ∧ Allocated n p.returned ∧
    Returned n p.returned ∧ p.returned.value = p.expected.value

theorem verifies {p : Program} {x n s} (names : p.returned = p.expected)
    (arg : DateFields.number p.input = some x) (clip : TimeClip.run x = .finite n)
    (date : ISO.render (.finite n) = some (.normal s)) : Verified p := by
  have valid := TimeClip.valid x
  rw [clip] at valid
  have made := created valid
  have iso := (ISO.present made.holds.slot).trans date
  refine ⟨x,n,s,DateFields.numbered arg,TimeClip.run_iff.mp clip,made,
    ⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩,primitive n,invoked valid iso,⟨rfl,?_⟩,
    ISO.sound iso,(Harness.same_iff _ _).mpr rfl,allocated n _,returned n _,(identity _ _).mpr names⟩
  all_goals
    exact fun _ => ⟨_,Search.parent made.holds.node rfl rfl
      (.own (o := DateJSONRealm.proto) rfl rfl),.data⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨eq,ran⟩ := ok
  cases arg : DateFields.number p.input with
  | none => rw [arg] at ran; cases ran
  | some x =>
    rw [arg] at ran
    change (ISO.render (TimeClip.run x)).any successful = true at ran
    cases clip : TimeClip.run x with
    | invalid => rw [clip] at ran; cases ran
    | finite n =>
      rw [clip] at ran
      cases got : ISO.render (.finite n) with
      | none => rw [got] at ran; cases ran
      | some out =>
        rw [got] at ran
        cases out with
        | normal => exact verifies eq arg clip got
        | _ => cases ran

end JsProof.Test262.DateJSONResult
