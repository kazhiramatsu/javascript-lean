import Test262RegExpLegacyDirectEffects
import Test262RegExpLegacyKeys

/-! Accessor dispatch depends on the value read from an own data
field of the returned descriptor. The callable guard is quantified over
the initial slots and every implicit ToString implementation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDirect
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)
open RegExpLegacyBag
open Objects.ArrayCallback.Dense (buffer ops request events executes)
open Objects.FunctionDispatch (ListFrom Invoke)

def word (s : String) : V := .primitive (.text ((bytes s).map Char.toNat))
def actions := [word "get",word "set"]
def letters (v : V) := decide (v = word "get") || decide (v = word "set")

def Input (n : Name) := ∃ b, n = .field .input b

theorem input {n : Name} (ok : n.setter.isSome = true) : Input n := by
  cases n with
  | capture _ => cases ok
  | field f b =>
    cases f with
    | input => exact ⟨b,rfl⟩
    | _ => cases ok

def Setter (cast : Convert Unit) (n : Name) (u : Store) (j : Nat) :=
  ∃ b, n = .field .input b ∧ ReadsSetter u n j ∧
    Reads u j Part.setter.key (.object (setterId b)) ∧ CallsFailed cast u j (setterId b)

def Access (cast : Convert Unit) (both : Bool) (h : Store) (n : Name) :=
  ∃ j u, Exposed h u n j ∧ ReadsGetter u n j ∧ CallsFailed cast u j n.getter ∧
    (both = true → Dense cast u actions letters ∧ Setter cast n u j)

theorem access (cast : Convert Unit) {both : Bool} {n : Name} {h}
    (present : Own h n) (required : both = true → Input n) : Access cast both h n := by
  obtain ⟨j,u,recorded⟩ := expose present
  obtain ⟨obj,node,_⟩ := present
  have new := recorded.2.distinct node
  refine ⟨j,u,recorded,getter recorded,sequence (guarded_get cast n) new,?_⟩
  intro use
  obtain ⟨b,same⟩ := required use
  cases same
  exact ⟨dense cast _ (by decide) (by decide),
    b,rfl,setter recorded,recorded.2.read (f := .setter) rfl,sequence (guarded_set cast b) new⟩

def available (both : Bool) (n : Name) := if both then n.setter.isSome else true
def Each (cast : Convert Unit) (both : Bool) (n : Name) :=
  Access cast both fresh n ∧ ∀ h, Own h n → Access cast both h n

theorem each (cast : Convert Unit) {both n} (ok : available both n = true) :
    Each cast both n := by
  have needed : both = true → Input n := by
    intro yes;rw [available,yes] at ok;exact input ok
  exact ⟨access cast ⟨owner,rfl,own n⟩ needed,fun _ present => access cast present needed⟩

def keys (a b : Name) : List V := [.primitive (.text a.units),.primitive (.text b.units)]
def accepted (both : Bool) : V → Bool
  | .primitive (.text u) =>
    match resolve u with
    | some n => available both n
    | none => false
  | _ => false

theorem pair (cast : Convert Unit) {a b both} (ha : available both a = true)
    (hb : available both b = true) : Dense cast fresh (keys a b) (accepted both) := by
  apply dense cast _ (by change 2 ≤ _;decide)
  rw [keys,List.all_cons,List.all_cons,accepted,accepted,resolves,resolves]
  dsimp only
  rw [ha,hb]
  rfl

end JsProof.Test262.RegExpLegacyDirect
