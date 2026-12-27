import Test262StringLocked
import Test262StringMutation
import Test262MethodCatch

/-! Active verification of a locked property uses the actual pre-state,
a distinct probe and SameValue on the readback. A caught delete tests
both the strict TypeError and the sloppy false result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface
open Objects
open StringScripts (World getter)
open StringLocked (value Locked Proved)
open Values (Text Datum Number)

inductive Trial where
  | datum (d : Datum)
  | closure (body : Text)
  | length
  deriving Lean.ToExpr

def closure (s : Text) (h : World) : Option (Objects.Value × World) := do
  let body := StringScripts.Body.mk none (.give (.atom (.datum (.text s))))
  let (.data v _ _ _,t) ← StringScripts.field (.method body) h | none
  return (v,t)

def moveLength : Nat → Nat
  | 0 => 1
  | n+1 => n

def num (n : Nat) := Objects.Value.primitive (.number (Number.ofNat n))

def trial (h : World) (i : ObjectId) (k : Key) (old : Objects.Value) :
    Trial → Option (Objects.Value × World)
  | .datum d => some (.primitive d,h)
  | .closure body => closure body h
  | .length => do
    let .primitive (.text units) ← StringScripts.unbox h 14 i | none
    guard (k = Assign.lengthKey ∧ units.length ≤ 2^53 ∧ old = num units.length)
    return (num (moveLength units.length),h)

theorem move_exact (small : n ≤ 2^53) :
    (Number.ofNat (moveLength n)).finiteUnits = some (false,moveLength n * 2^1074) := by
  apply Number.natural_exact
  cases n with
  | zero => exact (by decide : 1 ≤ 2^53)
  | succ m => exact Nat.le_trans (Nat.le_succ _) small

inductive Probe where
  | present
  | hidden
  | count (expected : Nat)
  | delete
  | verifyDelete
  | verifyWrite (x : Trial)
  | verifyFlags (writable enumerable configurable : Bool)
  deriving Lean.ToExpr

def Probe.helper : Probe → Bool
  | .verifyDelete | .verifyWrite _ | .verifyFlags .. => true
  | _ => false

def tryValue (h : World) (i : ObjectId) (k : Key) (old : Objects.Value) (x : Trial) :
    Option World := do
  let (v,t) ← trial h i k old x
  let prior ← StringLocked.value t i k
  if prior = old ∧ old ≠ v then return t else none

def inspect (h : World) (i : ObjectId) (k : Key) (p : Probe) : Option World := do
  let old ← StringLocked.value h i k
  match p with
  | .count n => if n = 0 then return h else none
  | .verifyWrite x => tryValue h i k old x
  | .verifyFlags false false false => tryValue h i k old .length
  | .verifyFlags .. => none
  | _ => return h

def Tried (h : World) (i : ObjectId) (k : Key) (old : Objects.Value) (x : Trial) (t : World) :=
  ∃ v, trial h i k old x = some (v,t) ∧ Proved t i k old v

theorem tested (ok : tryValue h i k old x = some t) : Tried h i k old x t := by
  obtain ⟨⟨v,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨prior,got,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next yes =>
    cases last
    obtain ⟨rfl,diff⟩ := yes
    exact ⟨v,made,(StringLocked.value_iff.mp got).verified diff⟩
  next => cases last

def DeleteBranches (h : World) (i : ObjectId) (k : Key) :=
  (Deletion.remove h i k).map (Deletion.enforce false) = some (.normal false,h) ∧
  (Deletion.remove h i k).map (Deletion.enforce true) = some (.typeError,h) ∧
  MethodFacts.Instance 4 2 true ∧ MethodFacts.Instance 5 3 false

def Passed (h : World) (i : ObjectId) (k : Key) (p : Probe) (t : World) :=
  ∃ v, Locked h i k v ∧ match p with
  | .present => t = h
  | .hidden => ¬Properties.Enumerates h i k ∧ t = h
  | .count expected => t = h ∧ ∀ ks, (∀ q, q ∈ ks → Properties.Enumerates h i q) →
      StringLocked.visits k ks = expected
  | .delete | .verifyDelete => DeleteBranches h i k ∧ t = h
  | .verifyWrite x => Tried h i k v x t
  | .verifyFlags w e c => w = false ∧ e = false ∧ c = false ∧ Tried h i k v .length t

theorem inspected (ok : inspect h i k p = some t) : Passed h i k p t := by
  obtain ⟨old,got,cont⟩ := Assign.bind_some_iff.mp ok
  have locked := StringLocked.value_iff.mp got
  refine ⟨old,locked,?_⟩
  cases p with
  | present => cases cont;rfl
  | hidden => cases cont;exact ⟨locked.hidden,rfl⟩
  | count n =>
    cases n with
    | zero => cases cont;exact ⟨rfl,fun _ valid => locked.count valid⟩
    | succ => cases cont
  | delete | verifyDelete =>
    cases cont
    exact ⟨⟨locked.delete.2.1,locked.delete.2.2,MethodFacts.native_instance,
      MethodFacts.separate_instance⟩,rfl⟩
  | verifyWrite => exact tested cont
  | verifyFlags w e c =>
    cases w <;> cases e <;> cases c
    · exact ⟨rfl,rfl,rfl,tested cont⟩
    all_goals cases cont

end JsProof.Test262.StringSurface
