import JModelIsolatedRead
import FlowObjectEffect
import ObjectJSONReviver

/-!
A heap operation may return normally, throw, signal TypeError, or fail
to have a supported transition. Only the normal case is sequenced into
the next JSON operation. Abrupt exits retain their heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONEffect
open Objects
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
variable {S A B : Type}

abbrev Op (S A : Type) := Flow.ObjectEffect.Code S Empty Empty A
abbrev Step (S A : Type) := Heap S → Option (Outcome S A)
abbrev Emit (x : Op S A) (s : Heap S) (out : Outcome S A) :=
  Ends x s out.1 out.2

def lift (act : Step S A) : Op S A := Flow.ObjectEffect.lift act

def proceed (x : Op S A) (k : A → Op S B) : Op S B :=
  Flow.ObjectEffect.next x k

theorem emitted {x : Op S A} {h : Heap S} {out : Outcome S A} :
    Emit x h out ↔ effect x h = some out := by
  rw [Emit,AsyncMachine.relation,Flow.Linear.runs_iff]

theorem lifted (f : Step S A) (h : Heap S) : effect (lift f) h = f h :=
  Flow.Linear.action _ _ _

theorem followed (x : Op S A) (k : A → Op S B) (h : Heap S) :
    effect (proceed x k) h = Reviver.thenDo (effect x h) (fun a => effect (k a)) := by
  rw [proceed,Flow.ObjectEffect.next,Flow.Linear.sequence]
  cases effect x h with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem raises {x : Op S A} {k : A → Op S B} {s t e}
    (threw : Ends x s (.throwValue e) t) : Ends (proceed x k) s (.throwValue e) t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff] at threw ⊢
  rw [followed,threw]
  rfl

theorem rejects {x : Op S A} {k : A → Op S B} {s t}
    (error : Ends x s .typeError t) : Ends (proceed x k) s .typeError t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff] at error ⊢
  rw [followed,error]
  rfl

theorem normal {x : Op S A} {k : A → Op S B} {s t a out u}
    (ok : Ends x s (.normal a) t) :
    Ends (proceed x k) s out u ↔ Ends (k a) t out u := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff] at ok ⊢
  rw [followed,ok,AsyncMachine.relation,Flow.Linear.runs_iff]
  rfl

theorem chain {one two : Option (Outcome S A)}
    {a b : A → Heap S → Option (Outcome S B)} (eq : one = two)
    (body : ∀ v h, a v h = b v h) : Reviver.thenDo one a = Reviver.thenDo two b := by
  cases eq
  cases one with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_|_|_,_⟩
    · exact body _ _
    · rfl
    · rfl

end JsProof.JSCert.Registered.JSONEffect
