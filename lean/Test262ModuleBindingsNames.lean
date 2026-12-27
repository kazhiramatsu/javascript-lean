import Test262ModuleBindingsGraph

/-!
Identifier resolution and typeof. In a fresh realm an unresolvable
reference produces the text undefined only under typeof. A resolved
import that points to an uninitialized lexical binding still throws.
Each location includes the identity of the defining module.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive

-- Realm.available is intentionally restricted to lower-case names.
-- Additionally allow single ASCII capital letters, after checking all
-- 26 against the module host in the same fresh realm as the source.
def fresh (x : String) : Bool :=
  Realm.available x || match bytes x with
  | [c] => 'A' ≤ c && c ≤ 'Z'
  | _ => false

def World.missing (s : World) (k : Location) : Bool :=
  fresh k.localName && (slot k s.env).isNone

def World.address (s : World) (k : Location) : Option Location := do
  match ← slot k s.env with
  | .direct .. => return k
  | .indirect target => return target

def contents (k : Location) : List (Location × List Datum) → Option (List Datum)
  | [] => none
  | (key,data)::rest => if k = key then some data else contents k rest

def World.array (s : World) (k : Location) : Option (List Datum) := do
  let target ← s.address k
  let .direct _ (some _) ← slot target s.env | none
  contents target s.arrays

-- The core has no array values. A reference to an initialized log
-- must take the explicit array path. Its backing marker cannot leak
-- through a direct or imported scalar expression.
def World.scalar (s : World) (k : Location) : Bool :=
  match s.address k with
  | none => false
  | some target => (contents target s.arrays).isNone

def World.readable (s : World) (m : String) : ModuleLive.Expr → Bool
  | .literal _ => true
  | .name x | .typeOf x | .call x _ => s.scalar ⟨m,x⟩
  | _ => false

def World.observes (s : World) (m : String) : Cmd → Bool
  | .observe _ a b => s.readable m a && s.readable m b
  | .throws _ (.read a) => s.readable m a
  | .throws _ (.assign x _) => s.scalar ⟨m,x⟩
  | _ => true

def value (s : World) (k : Location) : Option ModuleLive.Completion :=
  if s.missing k then some (.raised .reference)
  else if s.scalar k then ModuleLive.get s.env k else none

def typeOf (s : World) (k : Location) : Option ModuleLive.Completion := do
  if s.missing k then return .value (string "undefined")
  match ← value s k with
  | .raised e => return .raised e
  | .value v => return .value (string v.typeName)

theorem unresolvable {s : World} {k} (h : s.missing k = true) :
    value s k = some (.raised .reference) ∧
      typeOf s k = some (.value (string "undefined")) := by
  rw [typeOf,value,h]
  exact ⟨rfl,rfl⟩

theorem absent {s : World} {k} (h : s.missing k = true) : slot k s.env = none := by
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h).2

theorem lexical_dead_zone {s : World} {k target b}
    (origin : slot k s.env = some (.indirect target))
    (cell : slot target s.env = some (.direct b none))
    (data : contents target s.arrays = none) :
    typeOf s k = some (.raised .reference) := by
  have live : s.missing k = false := by
    rw [World.missing,origin]
    exact Bool.and_false _
  have plain : s.scalar k = true := by
    rw [World.scalar,World.address,origin]
    change (contents target s.arrays).isNone = true
    rw [data]
    rfl
  have got : ModuleLive.get s.env k = some (.raised .reference) := by
    rw [ModuleLive.get,origin]
    change localRead _ _ = _
    rw [localRead,cell]
    rfl
  have read : value s k = some (.raised .reference) := by
    rw [value,live,plain]
    exact got
  rw [typeOf,live]
  change (value s k >>= _) = _
  rw [read]
  rfl

theorem imported_immutable {s : World} {k target}
    (origin : slot k s.env = some (.indirect target)) (v : V) :
    setValue s.env k v = some (.raised .typeError,s.env) := by
  rw [setValue,origin]
  rfl

theorem other_module {s : World} {m n x d}
    (apart : m ≠ n) :
    slot ⟨n,x⟩ (put s.env ⟨m,x⟩ d) = slot ⟨n,x⟩ s.env :=
  elsewhere _ (fun eq => apart (congrArg Modules.Binding.owner eq.symm)) _

end JsProof.Test262.ModuleBindings
