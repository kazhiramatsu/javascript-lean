import Test262DateArgumentState
import Test262DateFields

/-!
After a conversion, allocate the Date only for a normal time value.
A TypeError acquires its own exception object in the post-call heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateArgument
open Objects Objects.Dates
open DateJSONRealm (realm)

inductive Expect where
  | read (valueOf : Bool) (expected : DateFields.Term)
  | error (isType : Bool)
  deriving Lean.ToExpr

def compares : Expect → Objects.Completion Epoch → Bool
  | .read _ a,.normal e => (DateFields.number a).any (Canonical.number e).sameValue
  | .error isType,.typeError => isType
  | _,_ => false

inductive Read (w : Store) (i : ObjectId) (e : Epoch) : Bool → Prop where
  | value : DateValueSlot.ValueRead realm 18 w i e → Read w i e true
  | time : DateRealm.Resolved realm .getTime w i →
      enter w (.object i) [] (getter .getTime) = some (.normal e,w) → Read w i e false

inductive Observed (w : Store) : Expect → Objects.Completion Epoch → Store → Prop where
  | value : DateRealm.Created realm w e i t → Read t i e method →
      e.value = .primitive (.number (Canonical.number e)) → DateFields.Numbered a n →
      (Canonical.number e).sameValue n = true → Observed w (.read method a) (.normal e) t
  | error : DateRealm.Caught realm w t → w.extendsHeap t → Observed w (.error true) .typeError t

theorem Ready.result {w i e} (pre : Ready w) (obj : DateRealm.Holds realm w i e)
    (valueOf : Bool) : Read w i e valueOf := by
  cases valueOf with
  | false => exact .time (DateRealm.resolved pre.date obj) (same_heap obj.slot rfl).1
  | true =>
    obtain ⟨_,node,part⟩ := pre.value
    refine .value ⟨obj,rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node part),.data⟩,?_⟩
    rw [DateValueSlot.invoke,obj.slot]; rfl

theorem observed {u w a c} (pre : Ready w) (ran : Execute u (c,w.heap))
    (ok : compares a c = true) : ∃ t, Observed w a c t ∧ Ready t := by
  cases a with
  | read method x =>
    cases c with
    | normal e =>
      change (DateFields.number x).any (Canonical.number e).sameValue = true at ok
      cases got : DateFields.number x with
      | none => rw [got] at ok; cases ok
      | some n =>
        rw [got] at ok
        obtain ⟨_,_,made⟩ := DateRealm.create pre.date (Argument.clipped ran)
        have ready := pre.keep made.extendsOld
        exact ⟨_,.value made (ready.result made.holds _) (by cases e <;> rfl)
          (DateFields.numbered got) ok,ready⟩
    | _ => cases ok
  | error isType =>
    cases c with
    | typeError =>
      change isType = true at ok
      cases ok
      obtain ⟨_,caught,ext⟩ := DateRealm.caught pre.date
      exact ⟨_,.error caught ext,pre.keep ext⟩
    | _ => cases ok

theorem Observed.keeps {w t a c} (h : Observed w a c t) : w.extendsHeap t := by
  cases h with
  | value made => exact made.extendsOld
  | error _ ext => exact ext

end JsProof.Test262.DateArgument
