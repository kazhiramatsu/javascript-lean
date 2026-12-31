import Test262DateJSONSequenceResults

/-! The handler does not identify thrown numbers with primitive returns. Identity checks retain the actual object reference. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

inductive Claim where
  | primitive (x : Datum)
  | typeError
  | thrown (how : Trap)
  | identity
  deriving Lean.ToExpr

abbrev Completion := Objects.Completion V

def answer (h : H) : Claim → Completion → Option H
  | .primitive x,.normal (.primitive y) => if same y x then some h else none
  | .typeError,.typeError => typeFailure h
  | .thrown trap,.throwValue (.primitive (.number n)) => handle h n trap
  | .identity,.normal (.object j) => if h.extra.result = some j then some h else none
  | _,_ => none

inductive Answered (h : H) : Claim → Completion → H → Prop where
  | same : Harness.Returns (some true) y x → Answered h (.primitive x) (.normal (.primitive y)) h
  | error : (∀ slots, ∃ w, DateRealm.Caught DateHintRealm.realm ⟨h,slots⟩ w ∧ w.heap = t) →
      Answered h .typeError .typeError t
  | thrown : Handled h n trap → Answered h (.thrown trap) (.throwValue (.primitive (.number n))) h
  | identity : h.extra.result = some j → Answered h .identity (.normal (.object j)) h

theorem answered {h c out t} (ok : answer h c out = some t) : Answered h c out t := by
  cases c <;> cases out <;> try cases ok
  · rename_i x
    cases x <;> try cases ok
    rw [answer] at ok
    split at ok
    · next good => cases ok; exact .same (compared good)
    · cases ok
  · exact .error (caught ok)
  · rename_i x
    cases x <;> try cases ok
    rename_i d
    cases d <;> try cases ok
    obtain ⟨did,rfl⟩ := handled ok
    exact .thrown did
  · rename_i x
    cases x <;> try cases ok
    rw [answer] at ok
    split at ok
    · next good => cases ok; exact .identity good
    · cases ok

def issue (h : H) (arg : Receiver) (c : Claim) : Option H := do
  let (v,m) ← call h arg
  answer m c v

def Issued (h : H) (arg : Receiver) (c : Claim) (t : H) :=
  ∃ v m, Called h arg (v,m) ∧ Answered m c v t

theorem issued {h arg c t} (ok : issue h arg c = some t) : Issued h arg c t := by
  obtain ⟨⟨v,m⟩,used,response⟩ := Assign.bind_some_iff.mp ok
  exact ⟨v,m,invoked used,answered response⟩

end JsProof.Test262.DateJSONSequence
