import Test262ArraySizeForeign

/-!
Check every local invocation against its own requested error or
Boolean result. On the host path verify overflow, the internal
assignment and the exception's inherited constructor in both modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)

def Expected.status (h : Memory) : Expected → Objects.Completion V
  | .typeError => .typeError
  | .refused => .normal (.primitive (.flag false))
  | .rangeError => .throwValue (.object h.nodes.length)

def Attempt.identified (a : Attempt) (t : Memory) :=
  let e := a.prepare.2.nodes.length
  if a.expect = .rangeError then
    decide (get inert t e (key "constructor") (.object e) 2 = some (.normal (.object 4),t))
  else true

def Attempt.check (a : Attempt) : Bool :=
  match SetLength.invoke (methods 3) 2 a.request a.prepare.2 with
  | some (status,t) => decide (status = a.expect.status a.prepare.2) && a.identified t
  | none => false

def Attempt.Passed (a : Attempt) : Prop :=
  ∃ t, Invoked (methods 3) 2 a.request a.prepare.2 (a.expect.status a.prepare.2,t) ∧
    (a.expect = .rangeError →
      let e := a.prepare.2.nodes.length
      a.prepare.2.node e = none ∧ Get inert t e (key "constructor") (.object e) 2
        (.normal (.object 4),t))

theorem Attempt.check_iff {a : Attempt} : a.check = true ↔ a.Passed := by
  constructor
  · intro ok
    unfold check at ok
    cases ran : SetLength.invoke (methods 3) 2 a.request a.prepare.2 with
    | none => rw [ran] at ok;cases ok
    | some out =>
      obtain ⟨status,t⟩ := out
      rw [ran] at ok
      obtain ⟨same,seen⟩ := Bool.and_eq_true_iff.mp ok
      cases of_decide_eq_true same
      refine ⟨t,SetLength.invoked_iff.mp ran,?_⟩
      intro kind
      rw [identified,ite_eq_left kind] at seen
      exact ⟨a.prepare.2.allocate_fresh {},get_iff.mpr (of_decide_eq_true seen)⟩
  · rintro ⟨t,done,seen⟩
    rw [check,SetLength.invoked_iff.mpr done]
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,?_⟩
    rw [identified]
    split
    next eq => exact decide_eq_true (get_iff.mp (seen eq).2)
    · rfl

theorem Attempt.effect {a : Attempt} (ok : a.Passed) :
    ∃ out, Applied (methods 3).numbers 3 2 a.fields.fields a.prepare.2 out ∧
      (a.request.report 2 out).1 = a.expect.status a.prepare.2 := by
  obtain ⟨t,⟨out,ran,eq⟩,_⟩ := ok
  exact ⟨out,definition.mp ran,congrArg Prod.fst eq⟩

def verify (host : Bool) : Program → Bool
  | .localCalls xs => !host && !xs.isEmpty && xs.all Attempt.check
  | .otherRealm n expected => host && decide (expected = .rangeError) && !SetLength.compare n n

inductive Passed : Bool → Program → Prop where
  | localDone : xs ≠ [] → (∀ a ∈ xs, Attempt.Passed a) → Passed false (.localCalls xs)
  | elsewhere : Foreign.overflow n →
      (∀ strict, Invoked (methods Foreign.here) Foreign.arrayId
        (.assign strict (.primitive (.number n))) Foreign.start
        (.throwValue (.object Foreign.faultId),Foreign.allocated.2)) →
      (∀ call, Get call Foreign.allocated.2 Foreign.faultId (key "constructor")
        (.object Foreign.faultId) 2 (.normal (.object Foreign.localRange),Foreign.allocated.2)) →
      Passed true (.otherRealm n .rangeError)

variable {host : Bool} {p : Program}

theorem verify_iff : verify host p = true ↔ Passed host p := by
  constructor
  · intro ok
    cases p with
    | localCalls xs =>
      rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',
        Values.checked_all] at ok
      obtain ⟨⟨rfl,some⟩,checked⟩ := ok
      exact .localDone (fun empty => by rw [empty] at some;cases some)
        (fun a m => Attempt.check_iff.mp (checked a m))
    | otherRealm n kind =>
      rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
      obtain ⟨⟨rfl,rfl⟩,bad⟩ := ok
      exact .elsewhere bad (Foreign.failed bad)
        (fun call => (Foreign.current_error call).2.2.2.2.1)
  · intro passed
    cases passed with
    | @localDone xs exists' ok =>
      cases xs with
      | nil => exact False.elim (exists' rfl)
      | cons a xs =>
        rw [verify,Bool.and_eq_true,Values.checked_all]
        exact ⟨rfl,fun x m => Attempt.check_iff.mpr (ok x m)⟩
    | elsewhere bad _ _ =>
      unfold Foreign.overflow at bad
      rw [verify,bad];rfl

def Pass (host strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed host p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify host p = true) (strict : Bool) :
    Pass host strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,read,verify_iff.mp checked⟩
end JsProof.Test262.ArraySize
