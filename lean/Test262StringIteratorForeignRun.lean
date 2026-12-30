import Test262StringIteratorForeignRead

/-! The local prototype is deliberately used as this for the first
call. The second call uses a generator made by the fixed expression
in the freshly supplied realm. The result object is created while its
generator context is running. The expected record is created here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringIteratorForeign
open Objects
open Objects.Strings.Iteration
open StringIteration (initial Frame install start observed)
open StringScripts (World getter)
open Values (Text Datum)

def valid (p : Program) :=
  Strings.allowed p.firstText && Strings.allowed p.nextText &&
  decide (p.code = Assignments.ascii payload)

def check (p : Program) : Bool :=
  let r := resume (.ready input)
  valid p && Harness.same (observed r) (.text p.value) &&
    Harness.same (.flag r.value.isNone) (.flag p.done)

structure Verified (p : Program) : Prop where
  localStart : Created initial p.firstText (here p.firstText)
  firstCall : Borrowed (here p.firstText)
  bad : Rejected p.firstText
  secondStart : Created (here p.firstText).heap p.nextText (later p.firstText p.nextText)
  secondCall : Borrowed (later p.firstText p.nextText)
  source : indirect p.code
  externalStart : Created initial input (start input)
  distinct : identity .home (here p.firstText) ≠ identity .home (later p.firstText p.nextText) ∧
    identity .home (here p.firstText) ≠ identity .guest (start input) ∧
    identity .home (later p.firstText p.nextText) ≠ identity .guest (start input)
  resumed : ∃ r next,
    Advances (.ready input) r ∧ r.value.isSome = true ∧
    borrow (identity .guest (start input)) (both p.firstText p.nextText input) = (.normal r,next) ∧
    lookup (identity .guest (start input)) next = some r.after ∧
    lookup (identity .home (here p.firstText)) next = some (.ready p.firstText) ∧
    lookup (identity .home (later p.firstText p.nextText)) next = some (.ready p.nextText) ∧
    Deep p.firstText p.nextText input r (.text p.value) p.done

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨pair,done⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨good,value⟩ := (Bool.and_eq_true _ _).mp pair
  obtain ⟨sizes,fixed⟩ := (Bool.and_eq_true _ _).mp good
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp sizes
  obtain ⟨firstMethod,lastMethod⟩ := method p.firstText p.nextText
  have move := advances (.ready input)
  obtain ⟨slot,hit,changed,prev,own⟩ := live p.firstText p.nextText input _ move
  exact ⟨first (Strings.allowed_iff.mp a),firstMethod,rejected _,
    second _ (Strings.allowed_iff.mp b),lastMethod,pinned (of_decide_eq_true fixed),
    first (Strings.allowed_iff.mp rfl),distinction _ _ _,
    _,slot,move,rfl,hit,changed,prev,own,compared _ _ _ _ value done⟩

end JsProof.Test262.StringIteratorForeign
