import Test262BufferAttemptModel
import Test262RealmNames
import ObjectCompoundEnv

/-!
Unresolvable ab in the presence of a distinct sab binding. The absence of the
name from the surrounding realm is also checked by the observer. A successful get
of sab would invoke grow even for an unchanged size or a rejected shrink.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBoundary
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt


open Compound.Env (Context Record resolve read Resolves resolve_iff)
open BufferSlots.Read (ascii)

/-- The projected global has one initialized buffer binding and an unassigned var result.
The active buffer has object id 1. The ReferenceError, if needed, is a fresh object. -/
def environment : Heap Unit :=
  ⟨[{properties := [(.string (ascii "sab"),.data (.object 1) true true false),
                     (.string (ascii "result"),.data .undef true true false)]},{}],()⟩

def exception (h : Heap Unit) : Objects.Value × Heap Unit :=
  let (id,t) := h.allocate {}
  (.object id,t)

def context (strict : Bool) (name : String) : Context Unit where
  name := ascii name
  strict := strict
  unscopables := 0
  calls := BufferAttempt.inert
  load := fun _ _ => none
  store := fun _ _ _ => none
  referenceError := exception

def scope : List Record := [.object 0 false]

def getValue (s : Bool) (name : String) : Option (Outcome Unit (Record × Objects.Value)) := do
  let c := context s name
  let value ← resolve c environment scope
  value.bind fun binding t => read c t binding

theorem missing (s : Bool) :
    Realm.available "ab" = true ∧ Realm.names.contains "ab" = false ∧
    Resolves (context s "ab") environment scope (.normal none,environment) ∧
    getValue s "ab" = some (.throwValue (exception environment).1,(exception environment).2) ∧
    environment.node 2 = none ∧ (exception environment).2.node 2 = some {} := by
  exact ⟨rfl,Realm.unreserved rfl,resolve_iff.mp rfl,rfl,rfl,rfl⟩

theorem declared (s : Bool) :
    Resolves (context s "sab") environment scope (.normal (some (.object 0 false)),environment) ∧
    getValue s "sab" = some (.normal (.object 0 false,.object 1),environment) ∧
    getValue s "result" = some (.normal (.object 0 false,.undef),environment) := by
  cases s <;> exact ⟨resolve_iff.mp rfl,rfl,rfl⟩

inductive Effect where
  | missing
  | caughtRange
  | returned
  deriving Repr, DecidableEq, Lean.ToExpr

structure Growth where
  effect : Effect
  calls : Nat
  current : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def resulting (old : Nat) : Status → Option Growth
  | .admitted k => some ⟨.returned,1,k⟩
  | .rangeError => some ⟨.caughtRange,1,old⟩
  | _ => none

/-- A single-agent, unhandled-host projection. The successful growth branch assumes
available storage. The missing-reference case never enters the method. -/
def evaluate (strict : Bool) (name : String) (old cap n : Nat) : Option Growth := do
  let (result,_) ← getValue strict name
  match result with
  | .throwValue _ => return ⟨.missing,0,old⟩
  | .normal (_, .object 1) =>
    let report ← attempt .grow (some (.shared old (some cap))) (.number (.ofNat n))
    resulting old report.phase.status
  | _ => none

theorem no_invocation (s : Bool) (old cap n : Nat) :
    evaluate s "ab" old cap n = some ⟨.missing,0,old⟩ := by
  rw [evaluate,(missing s).2.2.2.1]; rfl

theorem called_once {s : Bool} {old cap n r}
    (entry : evaluate s "sab" old cap n = some r) : r.calls = 1 := by
  rw [evaluate,(declared s).2.1] at entry
  change resulting old (post .grow (.ofNat n) (.shared old (some cap))).status = some r at entry
  unfold resulting at entry
  split at entry <;> cases entry <;> rfl

end JsProof.Test262.BufferBoundary
