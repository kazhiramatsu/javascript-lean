import Test262RegExpBirthFlags
import Test262RegExpSetStatements
import ObjectGlobalVarWrite

/-! One optional var is instantiated before the first statement.
The stored matcher and its object identity survive until the next
assignment. Name reads must independently find the current identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCell
open Objects
open StringFlags (Realm)
open RegExpSetSite (Literal)
open Values (Text)

inductive Query where
  | test (s : Text) (expected : Bool)
  | miss (s : Text)
  | index (n : Nat)
  deriving Lean.ToExpr

inductive Command where
  | assign (source : Literal)
  | position (n : Nat)
  | inspect (literal : Option Literal) (query : Query)
  deriving Lean.ToExpr

structure Program where
  name : Option String
  body : List Command
  deriving Lean.ToExpr

structure Frame (α : Type) where
  realm : Realm
  current : Option (α × ObjectId)

variable {α : Type}

def prior (r : Frame α) : Objects.Value :=
  match r.current with
  | none => .undef
  | some (_,i) => .object i

def start (α : Type) (r : Realm) : Option String → Option (Frame α)
  | none => some ⟨r,none⟩
  | some name => do return ⟨← RegExpBirth.declare r name,none⟩

inductive Started (α : Type) (r : Realm) : Option String → Frame α → Prop
  | none : Started α r none ⟨r,none⟩
  | bound : RegExpBirth.Declared r name t → Started α r (some name) ⟨t,none⟩

theorem started (ok : start α r held = some f) : Started α r held f := by
  cases held with
  | none => cases ok;exact .none
  | some name =>
    obtain ⟨_,decl,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .bound (RegExpBirth.declared decl)

def resolve (r : Frame α) (name : Option String) : Option (α × ObjectId) := do
  let x ← name
  let (p,i) ← r.current
  if (RegExpBirth.lookup x i).check r.realm.heap then some (p,i) else none

def Resolved (r : Frame α) (name : Option String) (p : α) (i : ObjectId) :=
  ∃ x, name = some x ∧ r.current = some (p,i) ∧
    (RegExpBirth.lookup x i).Read r.realm.heap

theorem resolved (ok : resolve r name = some (p,i)) : Resolved r name p i := by
  obtain ⟨x,h,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨q,j⟩,read,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next hit =>
    cases done
    exact ⟨x,h,read,RegExpMatch.Lookup.read hit⟩
  next => cases done

end JsProof.Test262.RegExpCell
