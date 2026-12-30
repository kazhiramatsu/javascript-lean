import Test262IntlDisplayCodeRead
import ObjectIntlDisplayCodeOf
import Test262IntlDisplayRealm
import Test262ObjectBoxValues

/-!
A failing code allocates a fresh RangeError and execution resumes at the next assertion. Preserve the heap across all assertions. Translations need not exist for any accepted code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayCode
open Values Objects


open Intl.DisplayCode (Category Data invoke Store Valid wellFormed wellFormed_iff malformed_iff primitive
  returned raised bag options)
open Intl.Locales (text)
open Intl.Options (ascii)
open Intl.Options.Record (Initialized)
open IntlDisplay (Instance available instanceOf attached)

def checked (t : Category) (q : Query) :=
  Strings.allowed q.code && decide (wellFormed t q.code = q.stringResult)

def verify (p : Program) := available .display && !p.items.isEmpty && p.items.all (checked p.target)

def step (h : Store) (proto : ObjectId) (q : Query) :=
  if q.stringResult then h else (h.allocate {prototype:=some proto}).2

def finalHeap (proto : ObjectId) : Store → List Query → Store
  | h,[] => h
  | h,q::qs => finalHeap proto (step h proto q) qs

inductive Runs (slots : Intl.Slots) (self : Objects.Value) (t : Category) (data : Data)
    (proto : ObjectId) : Store → List Query → Store → Prop where
  | done : Runs slots self t data proto h [] h
  | success {q : Query} : q.stringResult = true → Valid t q.code →
      invoke slots self t data proto q.code h = some (.normal (text value),h) →
      (∀ heap, ObjectBox.typeof heap (text value) = text (ascii "string")) →
      Runs slots self t data proto h qs u → Runs slots self t data proto h (q::qs) u
  | failure {q : Query} : q.stringResult = false → ¬Valid t q.code →
      invoke slots self t data proto q.code h = some (.throwValue (.object h.nodes.length),next) →
      h.node h.nodes.length = none → next.node h.nodes.length = some {prototype:=some proto} →
      Runs slots self t data proto next qs u → Runs slots self t data proto h (q::qs) u

def branded (slots : Intl.Slots) (self : Objects.Value) :=
  Intl.initialized slots Intl.Service.display.name self = true

theorem run {t qs} (ok : List.all qs (checked t) = true) {slots self}
    (brand : branded slots self) (data : Data) (proto : ObjectId) (h : Store) :
    Runs slots self t data proto h qs (finalHeap proto h qs) := by
  induction qs generalizing h with
  | nil => exact .done
  | cons q qs ih =>
    rw [List.all_cons,checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [finalHeap,step]
    cases expected : q.stringResult with
    | true =>
      have valid := wellFormed_iff.mp (ok.1.2.trans expected)
      obtain ⟨v,out,_⟩ := returned ok.1.1 valid _ _ brand data proto h
      exact .success expected valid out (fun _ => rfl) (ih ok.2 h)
    | false =>
      have bad := malformed_iff.mp (ok.1.2.trans expected)
      obtain ⟨out,fresh,allocated⟩ := raised ok.1.1 bad _ _ brand data proto h
      exact .failure expected bad out fresh allocated (ih ok.2 _)

structure Passed (p : Program) : Prop where
  instance_ : Instance .display
  init : Initialized .display (bag p.target) (options p.target)
  visits : p.items.isEmpty = false
  arguments : ∀ q ∈ p.items, ∀ h : Store, Strings.Coerced Intl.Options.Range.ops h
    (text q.code) .string Intl.Options.Range.codec.asText (.normal q.code,h)
  calls : ∀ old data proto h, Runs (Intl.register old (attached .display).1 .display)
    (.object (attached .display).1) p.target data proto h p.items (finalHeap proto h p.items)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have inst := instanceOf ok.1.1
  refine ⟨inst,Intl.DisplayCode.chosen _,ok.1.2,?_,fun old => run ok.2 (inst.branded old)⟩
  intro q mem h
  have fact := (Values.checked_all _ _).mp ok.2 q mem
  rw [checked,Bool.and_eq_true] at fact
  exact primitive fact.1 h

end JsProof.Test262.IntlDisplayCode
