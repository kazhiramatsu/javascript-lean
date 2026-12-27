import Test262AsyncPatternThrowCorrect
import Test262AsyncPatternThrowFields
import Test262AsyncPatternThrowIterator

/-! Apply the failure lemmas to either a directly supplied argument or
    the value selected by the top-level default. The counters below are
    the existing binding evaluator's depth parameters. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Pattern bindPattern bindValue choose normal_bind abrupt_bind
  Sequence Cursor acquire restValues collect)

inductive AtPattern (p : Program) : Nat → Pattern → Val → Store → Prop where
  | direct : Prepared p v s → p.pattern = pat → AtPattern p 24 pat v s
  | initialized : Prepared p v s → p.pattern = .fallback pat init →
      (choose pat init v).run s = some (.ok input,u) → AtPattern p 23 pat input u

theorem stopped_iff {p : Program} {v : Val} {s t : Store} (pre : Prepared p v s) :
    Stopped p t ↔ (bindValue p.pattern v).run s = some (.error p.expected,t) :=
  ⟨fun h => call_abrupt.mp (h.exact pre),fun bad => ⟨v,s,pre,bad⟩⟩

theorem AtPattern.stopped {p : Program} {n : Nat} {pat : Pattern} {input : Val} {s t : Store}
    (start : AtPattern p n pat input s) :
    Stopped p t ↔ (bindPattern n pat input).run s = some (.error p.expected,t) := by
  cases start with
  | direct pre shape => rw [stopped_iff pre,shape] <;> rfl
  | initialized pre shape picked =>
    rw [stopped_iff pre,bindValue,shape,bindPattern,normal_bind picked]

theorem AtPattern.fields {p : Program} {n id : Nat} {xs : List Entry} {s t : Store}
    (start : AtPattern p (n+1) (.object (fieldList xs)) (.obj id) s) :
    Stopped p t ↔
      ∃ before item after u, xs = before ++ item :: after ∧
        Sequence (process (bindPattern n) (.obj id)) s before u ∧
        FieldFault (bindPattern n) (.obj id) item u p.expected t := by
  rw [start.stopped]
  exact first_field_iff (seen := [])

theorem AtPattern.acquisition {p : Program} {n : Nat} {xs : List Pattern}
    {v : Val} {s t : Store} (start : AtPattern p (n+1) (.array xs) v s)
    (failed : (acquire v).run s = some (.error p.expected,t)) :
    Stopped p t := by
  rw [start.stopped,bindPattern]
  exact abrupt_bind failed _

theorem AtPattern.exhausting {p : Program} {n k limit : Nat} {item : Pattern}
    {v : Val} {s u t : Store} {c : Cursor}
    (start : AtPattern p (n+1) (.array [.rest item]) v s)
    (obtained : (acquire v).run s = some (.ok c,u))
    (bound : (restValues c).run u = (collect limit c).run u)
    (failed : FailedPull c u k p.expected t) (enough : k < limit) :
    Stopped p t := by
  rw [start.stopped,bindPattern,normal_bind obtained,Destructuring.bindItems]
  exact abrupt_bind (bound.trans (failed.bound.mpr enough)) _

end JsProof.Test262.AsyncPatternThrow
