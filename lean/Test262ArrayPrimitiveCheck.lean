import Test262ArrayPrimitiveLength

/-!
Assertions inspect own data properties of this trial's receiver.
Raw type errors are distinguished from arbitrary JavaScript throws.
With the implicit assertion library and same-realm TypeError binding,
a type error satisfies the source's instanceof test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

def execute (m : Methods) : Operation → Option Answer
  | .readKey => fetch m
  | .assignKey v => put m (.primitive v)
  | .assignLength => assign m

def Executed (m : Methods) : Operation → Answer → Prop
  | .readKey => Fetched m
  | .assignKey v => Put m (.primitive v)
  | .assignLength => Assigned m

theorem execute_iff {m a out} : execute m a = some out ↔ Executed m a out := by
  cases a with
  | readKey => exact fetch_iff
  | assignKey => exact put_iff
  | assignLength => exact assign_iff

def own (h : Memory) (s : Text) : Option V := do
  let o ← h.node receiver
  let .data v _ _ _ ← o.own (.string s) | none
  return v

theorem own_read {h s v} (ok : own h s = some v) (call : Calls EventLog) :
    Get call h receiver (.string s) (.object receiver) 1 (.normal v,h) := by
  obtain ⟨o,node,rest⟩ := unpack ok
  cases slot : o.own (.string s) with
  | none => rw [slot] at rest;cases rest
  | some d =>
    rw [slot] at rest
    cases d with
    | accessor => cases rest
    | data =>
      cases rest
      exact ⟨_,.own node slot,.data⟩

def observed : Claim → Answer → Bool
  | .observed s v _, (.normal _,h) => decide (own h s = some (.primitive v))
  | .caught msg, (.throwValue e,_) => decide (e = .primitive (.text msg))
  | .typeError, (.typeError,_) => true
  | _,_ => false

inductive Observed : Claim → Answer → Prop where
  | read : own h s = some (.primitive v) →
      Observed (.observed s v skip) (.normal x,h)
  | caught : Observed (.caught msg) (.throwValue (.primitive (.text msg)),h)
  | typed : Observed .typeError (.typeError,h)

theorem observed_iff {c out} : observed c out = true ↔ Observed c out := by
  constructor
  · rcases out with ⟨status,h⟩
    intro ok
    cases c <;> cases status <;> try cases ok
    · exact .read (of_decide_eq_true ok)
    · unfold observed at ok
      cases of_decide_eq_true ok
      exact .caught
    · exact .typed
  · intro done
    cases done with
    | read slot => exact decide_eq_true slot
    | caught => exact decide_eq_true rfl
    | typed => rfl

def Trial.check (t : Trial) : Bool :=
  (execute t.methods t.action).any (observed t.claim)

def Trial.Valid (t : Trial) :=
  ∃ out, Executed t.methods t.action out ∧ Observed t.claim out

theorem check_iff {t : Trial} : t.check = true ↔ t.Valid := by
  constructor
  · intro ok
    unfold Trial.check at ok
    cases hit : execute t.methods t.action with
    | none => rw [hit] at ok;cases ok
    | some out =>
      rw [hit] at ok
      exact ⟨out,execute_iff.mp hit,observed_iff.mp ok⟩
  · rintro ⟨out,ran,accepted⟩
    rw [Trial.check,execute_iff.mpr ran]
    exact observed_iff.mpr accepted

theorem caught_before_diagnostic {m a s} (ok : Trial.Valid ⟨m,a,.caught s⟩) :
    ∃ h, execute m a = some (.throwValue (.primitive (.text s)),h) := by
  obtain ⟨out,step,proof⟩ := ok
  cases proof
  exact ⟨_,execute_iff.mpr step⟩

theorem normal_before_catch {m a s v msg} (ok : Trial.Valid ⟨m,a,.observed s v (some msg)⟩) :
    ∃ x h, execute m a = some (.normal x,h) ∧
      ∀ call, Get call h receiver (.string s) (.object receiver) 1 (.normal (.primitive v),h) := by
  obtain ⟨out,step,proof⟩ := ok
  cases proof with
  | read valid => exact ⟨_,_,execute_iff.mpr step,own_read valid⟩
end JsProof.Test262.ArrayPrimitive
