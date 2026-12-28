import Test262TemplateCache
import Test262PropertyHelper

/-!
A nonextensible receiver is not by itself sufficient. The complete prototype chain must miss the key before assigning to a new property can be certified as harmless.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFrozen
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (Holds)
open TemplateValues.Template (cooked raw frozen)

def prop := key "test262Prop"
def value := Objects.Value.primitive (.flag true)

/-- Failure in [[Set]] is abrupt only for strict reference assignment.
The sloppy assignment expression completes with the original RHS. -/
def complete (strict : Bool) (v : V) : Outcome S Bool → Outcome S V
  | (.normal false,h) => if strict then (.typeError,h) else (.normal v,h)
  | out => strictResult v out

def assignTo (call : Calls S) (strict : Bool) (h : Heap S) (i : ObjectId)
    (k : Key) (v : V) (n : Nat) :=
  (Objects.set call h i k v (.object i) n).map (complete strict v)

theorem strictResultAgrees (call : Calls S) (h : Heap S) (i k v n) :
    assignTo call true h i k v n = strictSet call h i k v (.object i) n := by
  unfold assignTo strictSet
  cases Objects.set call h i k v (.object i) n with
  | none => rfl
  | some a =>
    obtain ⟨c,u⟩ := a
    cases c with
    | normal b => cases b <;> rfl
    | _ => rfl

variable {S : Type} {h : Heap S} {i : ObjectId} {k : Key} {n : Nat} {o : Object}

structure Missing (h : Heap S) (i : ObjectId) (k : Key) (n : Nat) : Prop where
  sealed : ∃ o, h.node i = some o ∧ o.extensible = false ∧ o.own k = none
  absent : Search h i k n none

def missing (h : Heap S) (i : ObjectId) (k : Key) (n : Nat) : Option Unit := do
  let o ← h.node i
  guard (o.extensible = false)
  guard (o.own k = none)
  let .none ← search h i k n | none
  pure ()

theorem missing_iff : missing h i k n = some () ↔ Missing h i k n := by
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨_,closed,ok⟩ := unpack ok
    obtain ⟨_,own,ok⟩ := unpack ok
    obtain ⟨v,seen,done⟩ := unpack ok
    cases v with
    | some => cases done
    | none => exact ⟨⟨o,node,allowed closed,allowed own⟩,search_iff.mpr seen⟩
  · rintro ⟨⟨o,node,closed,own⟩,seen⟩
    exact repack node (repack (permit closed) (repack (permit own) (repack seen.run rfl)))

theorem Missing.failed (m : Missing h i k n) (call : Calls S) (v : V) :
    Set call h i k v (.object i) n (.normal false,h) := by
  obtain ⟨o,node,closed,own⟩ := m.sealed
  exact ⟨_,m.absent,.absent (.closed node own closed)⟩

theorem Missing.unchanged (m : Missing h i k n) (call : Calls S) (v : V) :
    assignTo call false h i k v n = some (.normal v,h) ∧
    strictSet call h i k v (.object i) n = some (.typeError,h) ∧
    Get call h i k (.object i) n (.normal .undef,h) := by
  have denied := set_iff.mp (m.failed call v)
  refine ⟨?_,?_,⟨_,m.absent,.absent⟩⟩
  · rw [assignTo,denied]; rfl
  · rw [strictSet,denied]; rfl

/-- Frozen does not rule out an inherited setter. If a setter is found
the negative lookup test cannot succeed, even with a different budget. -/
theorem inherited {owner fn getter e c}
    (found : Search h i k m (some ⟨owner,.accessor getter (some fn) e c⟩)) :
    missing h i k n ≠ some () := by
  intro ok
  have miss := (missing_iff.mp ok).absent
  exact nomatch (found.mono (Nat.le_max_left m n)).deterministic
    (miss.mono (Nat.le_max_right m n))

end JsProof.Test262.TemplateFrozen
