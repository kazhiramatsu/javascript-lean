import Test262RegExpLegacyRealm
import Test262RegExpLegacyKeys

/-! Reflect.get and Reflect.set separate the receiver from the base.
A derived constructor starts on its own object and inherits the accessor.
Every abrupt access leaves the whole heap intact in both Script modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyReceiver
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess

open RegExpLegacyRealm

inductive Origin where
  | foreign | derived
  deriving DecidableEq, Repr, Lean.ToExpr

def Origin.heap : Origin → World Unit
  | .foreign => fresh
  | .derived => extended

def Origin.base : Origin → Nat
  | .foreign => 0
  | .derived => childId

def Origin.receiver : Origin → Objects.Value
  | .foreign => .object 4
  | .derived => .object childId

def Origin.fuel : Origin → Nat
  | .foreign => 1
  | .derived => 2

def Ready (cast : Convert Unit) : Origin → Prop
  | .foreign => fresh.node 0 = some owner ∧ fresh.node 4 =
      some ((bare 5).put prototype (.data (.object 7) false false false))
  | .derived => ClassDefinition.Selected (heritage cast) fresh (.object 0)
      (.normal ⟨0,some 3⟩,fresh) ∧ fresh.node childId = none ∧
      extended.node childId = some child ∧ extended.node (childId+1) = some members

theorem ready (cast : Convert Unit) (o : Origin) : Ready cast o := by
  cases o with
  | foreign => exact ⟨rfl,rfl⟩
  | derived => exact ⟨selected cast,rfl,rfl,rfl⟩

theorem exposed (o : Origin) (n : Name) : Exposes o.heap 0 o.base n o.fuel := by
  cases o with
  | foreign => exact local_key n
  | derived => exact inherited_key n

theorem not_home (o : Origin) : o.receiver ≠ .object 0 := by cases o <;> decide

inductive Operation where
  | get (key : Name)
  | set (short : Bool) (s : Text)
  deriving DecidableEq, Repr, Lean.ToExpr

def Threw (cast : Convert Unit) (o : Origin) : Operation → Prop
  | .get n => Get (call 0 cast) o.heap o.base n.key o.receiver o.fuel (.typeError,o.heap)
  | .set b s => Set (call 0 cast) o.heap o.base (Name.field .input b).key
      (.primitive (.text s)) o.receiver o.fuel (.typeError,o.heap)

theorem threw (cast : Convert Unit) (o : Origin) (a : Operation) : Threw cast o a := by
  cases a with
  | get n => exact refused_get (exposed o n) (not_home o)
  | set b s => exact refused_set (b := b) (exposed o (.field .input b)) rfl (not_home o)

inductive Assertions (cast : Convert Unit) (o : Origin) : List (Operation × Bool) → Prop where
  | nil : Assertions cast o []
  | cons {a xs} (raised : Threw cast o a) (rest : Assertions cast o xs) :
      Assertions cast o ((a,true)::xs)

theorem batch (cast : Convert Unit) (o : Origin) {xs : List (Operation × Bool)}
    (ok : xs.all Prod.snd = true) : Assertions cast o xs := by
  induction xs with
  | nil => exact .nil
  | cons row _ ih =>
    rcases row with ⟨a,b⟩
    rw [List.all_cons] at ok
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
    change b = true at yes
    cases yes
    exact .cons (threw cast o a) (ih tail)

inductive Body where
  | sequence (rows : List (Operation × Bool))
  | loop (typeError : Bool)
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  origin : Origin
  body : Body
  deriving DecidableEq, Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  match p.body with
  | .sequence rows => rows.all Prod.snd
  | .loop t => t

def Ran (cast : Convert Unit) (o : Origin) : Body → Prop
  | .sequence rows => Assertions cast o rows
  | .loop t => RegExpLegacyKeys.Visits (fun n => t = true ∧ Threw cast o (.get n)) 1 digits

def Verified (p : Program) := ∀ cast, Ready cast p.origin ∧ Ran cast p.origin p.body

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  intro cast
  refine ⟨ready cast _,?_⟩
  rcases p with ⟨o,w⟩
  cases w with
  | sequence xs => exact batch cast o ok
  | loop t => exact RegExpLegacyKeys.nine fun _ => ⟨ok,threw cast o _⟩

end JsProof.Test262.RegExpLegacyReceiver
