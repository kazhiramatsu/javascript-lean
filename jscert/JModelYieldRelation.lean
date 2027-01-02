import JModelYieldStart
import JModelPipeline
import Test262YieldRelation

/-!
A membership test may suspend on the outer generator or delegate to an inner iterator. The shared client observes done, value and the pending variable after each resume.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.RelationClient
open Test262 YieldControl
open YieldRelation (StoreData create get nextFn observe initial Ran)
open GeneratorMeta (key)

def protocol : Protocol YieldRelation.Op StoreData :=
  ⟨YieldRelation.effect,create,StoreData.outer,fun h => get h.heap h.outer (key "next"),
    fun _ => nextFn⟩

def client : Client YieldRelation.Op StoreData YieldRelation.Step where
  protocol := protocol
  send a := .primitive a.sent
  accepts a t i := decide (observe t i = some a.expected)

variable {s t : YieldRelation.State} {a : YieldRelation.Step} {xs : List YieldRelation.Step}

theorem step :
    Full client s (a :: xs) t ↔
      ∃ i u, YieldRelation.Next s (.primitive a.sent) i u ∧ observe u i = some a.expected ∧
        Full client u xs t := by
  rw [Full,cons client.protocol.fits]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr decide_eq_true_iff Iff.rfl)

theorem run_iff : Full client s xs t ↔ Ran s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      obtain ⟨ok,rfl⟩ := closed_iff.mp h
      exact .done ok
    · intro h
      cases h with
      | done ok => exact closed_iff.mpr ⟨ok,rfl⟩
  | cons x xs ih =>
    rw [step]
    constructor
    · rintro ⟨i,u,ran,saw,more⟩; exact .more ran saw (ih.mp more)
    · intro h
      cases h with
      | more ran saw next => exact ⟨_,_,ran,saw,ih.mpr next⟩

def Executed (strict : Bool) (p : YieldRelation.Program) :=
  ∃ s t, initial strict p.inherited p.code = some s ∧ Full client s p.commands t

theorem accepted {strict : Bool} {p : YieldRelation.Program} :
    Executed strict p ↔ YieldRelation.Passed strict p :=
  exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl run_iff

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String} :
    YieldRelation.Pass strict src ↔ Accepted sys w YieldRelation.lexAll YieldRelation.parse strict src
      (Executed strict) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl accepted.symm)

end JsProof.JSCert.Registered.RelationClient
