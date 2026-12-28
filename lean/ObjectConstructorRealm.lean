import ObjectOutcomeTrace
import ObjectRules

/-! ECMA-262 (2025) §§7.3.24 and 10.1.13–14 for ordinary constructors
whose [[Realm]] is known. Only a non-object prototype consults the
constructor's realm. Bound function and proxy recursion is outside
this projection. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ConstructorRealm
open Outcome (after Follows)
def protoKey := Key.string [112,114,111,116,111,116,121,112,101]

structure Realm where
  objectPrototype : ObjectId
  functionPrototype : ObjectId

structure Ops (S : Type) where
  calls : Calls S
  realm : ObjectId → Option Realm
  fuel : Nat

abbrev Default := Realm → ObjectId
variable {S : Type} {op : Ops S} {i j : ObjectId} {h u t : Heap S} {fallback : Default}

def choose (op : Ops S) (i : ObjectId) (fallback : Default) (v : Value) (t : Heap S) :
    Option (Outcome S ObjectId) :=
  match v with
  | .object p => some (.normal p,t)
  | .primitive _ | .symbol _ => do return (.normal (fallback (← op.realm i)),t)

inductive Chosen (op : Ops S) (i : ObjectId) (fallback : Default) :
    Value → Heap S → Outcome S ObjectId → Prop where
  | object : Chosen op i fallback (.object p) x (.normal p,x)
  | other : (∀ j, v ≠ .object j) → op.realm i = some r →
      Chosen op i fallback v x (.normal (fallback r),x)

theorem choose_iff :
    choose op i fallback v h = some out ↔ Chosen op i fallback v h out := by
  constructor
  · intro hit
    cases v with
    | object => cases hit;exact .object
    | primitive | symbol =>
      cases found : op.realm i with
      | none => rw [choose,found] at hit;cases hit
      | some r => rw [choose,found] at hit;cases hit;exact .other (by intro _ no;cases no) found
  · intro proof
    cases proof with
    | object => rfl
    | @other v _ _ nonobj found =>
      cases v with
      | object j => exact False.elim (nonobj j rfl)
      | primitive | symbol => rw [choose,found];rfl

def read (op : Ops S) (i : ObjectId) (fallback : Default) (h : Heap S) :=
  after (get op.calls h i protoKey (.object i) op.fuel) (choose op i fallback)

def Read (op : Ops S) (i : ObjectId) (fallback : Default) (h : Heap S) :=
  Follows (Get op.calls h i protoKey (.object i) op.fuel) (Chosen op i fallback)

theorem read_iff : read op i fallback h = some out ↔ Read op i fallback h out :=
  Outcome.after_iff (fun _ => get_iff.symm) fun _ _ => choose_iff

theorem realm_default
    (access : Get op.calls h i protoKey (.object i) op.fuel (.normal v,t))
    (nonobj : ∀ j, v ≠ .object j) (slot : op.realm i = some r) :
    read op i fallback h = some (.normal (fallback r),t) :=
  read_iff.mpr (.normal access (.other nonobj slot))

theorem own_object
    (access : Get op.calls h i protoKey (.object i) op.fuel (.normal (.object j),t)) :
    read op i fallback h = some (.normal j,t) := read_iff.mpr (.normal access .object)

theorem failed
    (access : Get op.calls h i protoKey (.object i) op.fuel (.throwValue e,t)) :
    read op i fallback h = some (.throwValue e,t) := read_iff.mpr (.thrown access)

def instanceObject (p : ObjectId) : Object := {prototype := some p}

def create (op : Ops S) (i : ObjectId) (h : Heap S) : Option (Outcome S ObjectId) :=
  after (read op i Realm.objectPrototype h) fun p t =>
    let (j,u) := t.allocate (instanceObject p)
    some (.normal j,u)

def Created (op : Ops S) (i : ObjectId) (h : Heap S) :=
  Follows (Read op i Realm.objectPrototype h) fun p t out =>
    ∃ j u, t.allocate (instanceObject p) = (j,u) ∧ t.node j = none ∧
      u.node j = some (instanceObject p) ∧ out = (.normal j,u)

theorem create_iff : create op i h = some out ↔ Created op i h out := by
  apply Outcome.after_iff (fun _ => read_iff)
  intro p t
  constructor
  · intro hit
    cases hit
    exact ⟨_,_,rfl,t.allocate_fresh (instanceObject p),t.node_allocate (instanceObject p),rfl⟩
  · rintro ⟨j,u,made,_,_,rfl⟩
    rw [made]

end JsProof.Objects.ConstructorRealm
