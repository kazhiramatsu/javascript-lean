import Test262ModuleJSONWorld
import Test262ObjectBoxNumbers

/-!
Object effects and assertions. Only named non-index keys are
assigned, so array length cannot change on assignment. A successful
verifyProperty probe performs an actual read, enumeration, trial write,
restoration and deletion. The last deletion is observable by aliases.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects
open GeneratorMeta (V Store key num str)

-- propertyHelper.js picks a test value based on the original value.
-- Only finite numeric data and nonnumeric primitives reach this probe.
def trial : Datum → Option V
  | .number n => do
    guard n.isFinite
    let one := Number.ofNat 1
    let delta := if n.isZero || ObjectBox.sign n then one else one.negate
    return .primitive (.number (← ObjectBox.numeric false n delta))
  | .text t =>
    if t = GeneratorMeta.ascii "unlikelyValue" then some (str "unlikelyValue2")
    else some (str "unlikelyValue")
  | .null | .flag _ => some (str "unlikelyValue")
  | _ => none

def verify (h : Store) (i : ObjectId) (name : Text) (expected : Expected) :
    Option (Bool × Store) := do
  let obj ← h.node i
  let .data (.primitive actual) true true true ← obj.own (.string name) | none
  if !(expected.writable && expected.enumerable && expected.configurable &&
    Harness.same expected.value actual) then return (false,h)
  let sample ← trial actual
  let final ← CopyScripts.verify h i name (.primitive actual) sample
  return (true,final)

theorem destructive {h i name exp final} (ok : verify h i name exp = some (true,final))
    (call : Calls Unit) :
    exp.writable = true ∧ exp.enumerable = true ∧ exp.configurable = true ∧
    ∃ v sample, Harness.same exp.value v = true ∧ trial v = some sample ∧
      CopyScripts.Probed call h i (.string name) (.primitive v) sample final ∧
      (∀ j, j ≠ i → final.node j = h.node j) := by
  unfold verify at ok
  obtain ⟨o,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,_,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next =>
    split at ok
    · cases ok
    next h =>
      have pos (b : Bool) (no : ¬(!b) = true) : b = true := by
        cases b
        · exact False.elim (no rfl)
        · rfl
      have yes := pos _ h
      simp only [Bool.and_eq_true] at yes
      obtain ⟨sample,t,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨final,done_,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact ⟨yes.1.1.1,yes.1.1.2,yes.1.2,_,sample,yes.2,t,
        CopyScripts.verify_sound call done_,(CopyScripts.verify_frame done_).2.1⟩
  next => contradiction

def noCalls : Calls Unit := fun _ _ _ h => (.typeError,h)

def install (h : Store) (i : ObjectId) (field : String) (d : Datum) : Option Store := do
  guard (identifier field && field != "__proto__" && field != "length")
  let (.normal true,h) ← Objects.set noCalls h i (key field) (.primitive d) (.object i) 3 | none
  return h

theorem installed {h i field d after} (ok : install h i field d = some after) :
    Objects.Set noCalls h i (key field) (.primitive d) (.object i) 3 (.normal true,after) := by
  unfold install at ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨result,called,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  · cases ok; exact set_iff.mpr called
  · contradiction

def action (c : Scope) (s : World) : Action → Option (Bool × World)
  | .same x y => do
    let l ← c.eval s x
    let r ← c.eval s y
    return (same l r,{s with checks := s.checks+1})
  | .array p => do
    let o ← s.heap.node (← c.object s p)
    return (o.prototype == some 1,{s with checks := s.checks+1})
  | .verify p (.string name) exp => do
    let i ← c.object s p
    let (pass,h) ← verify s.heap i name exp
    return (pass,{s with heap := h, checks := s.checks+1})
  | .verify _ _ _ => none
  | .write x name d => do
    let i ← c.object s ⟨x,[]⟩
    let h ← install s.heap i name d
    return (true,{s with heap := h})
  | .save k x => do
    let .data v ← c.binding x | none
    guard ((s.globals.own (key k)).isNone && Realm.available k)
    return (true,{s with globals := s.globals.put (key k) (.fresh v)})

theorem published {c s k x t} (ok : action c s (.save k x) = some (true,t)) :
    ∃ v, c.binding x = some (.data v) ∧ dataField t.globals (key k) = some v ∧
      t.heap = s.heap := by
  rw [action] at ok
  obtain ⟨ref,hit,ok⟩ := Assign.bind_some_iff.mp ok
  cases ref with
  | space => contradiction
  | data v =>
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    refine ⟨v,hit,?_,rfl⟩
    change dataField (s.globals.put _ _) _ = _
    rw [dataField,Object.own_put]
    rfl

end JsProof.Test262.ModuleJSON
