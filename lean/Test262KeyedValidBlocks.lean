import Test262KeyedValidInput

/-!
Block reading ties each collection variable to its own fresh constructor.
The two arguments of the constructor input must be references to exactly
the same outer binding. A block covers the complete method sequence and
all postconditions, including the order of the final observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open NanInputs (Container)

structure Block where
  kind : Container
  key : String
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (Reader Atom take word)

def same (name field : String) : List KeyedTable.Read.Atom :=
  [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,.word field]

def size (name : String) (expected : Nat) :=
  same name "size" ++ [.comma,.decimal expected,.rp,.semi]

def query (name field x expected : String) :=
  same name field ++ [.lp,.word x,.rp,.comma,.word expected,.rp,.semi]

def remove (name x : String) : List KeyedTable.Read.Atom :=
  [.word name,.dot,.word "delete",.lp,.word x,.rp,.semi]

def mapSequence (name x : String) : List KeyedTable.Read.Atom :=
  let checks := size name 1 ++ query name "has" x "true" ++ query name "get" x x
  checks ++ remove name x ++ size name 0 ++ query name "has" x "false" ++
    [.word name,.dot,.word "set",.lp,.word x,.comma,.word x,.rp,.semi] ++ checks

def setSequence (name x : String) : List KeyedTable.Read.Atom :=
  size name 1 ++ query name "has" x "true" ++ remove name x ++ size name 0 ++
    [.word name,.dot,.word "add",.lp,.word x,.rp,.semi] ++
    query name "has" x "true" ++ size name 1

def block (t : Tokens) : Option Block := do
  let (m,t) ← word (← take [.lc,.word "const"] t)
  guard (Realm.available m)
  let (b,t) ← KeyedTable.Read.kind (← take [.eq,.word "new"] t)
  guard (!b.weak)
  let t ← take [.lp,.lb] t
  let t ← if b.paired then take [.lb] t else some t
  let (x,t) ← word t
  guard (decide (x ≠ m))
  let t ← take [.comma,.word x] t
  let t ← if b.paired then take [.rb] t else some t
  let t ← take [.rb,.rp,.semi] t
  let t ← take (if b.paired then mapSequence m x else setSequence m x) t
  let [] ← take [.rc,.semi] t | none
  return ⟨if b.paired then .map else .set,x⟩

end Read

open Keyed.RoundTrip (Trace singleton mapActions setActions map_constructor
  set_constructor map_round_trip set_round_trip)

def Round (x : V) : Container → Prop
  | .map => ∀ reg id,
    (∀ (get : Keyed.Read) i, get i (Assign.indexKey 0) = some x → get i (Assign.indexKey 1) = some x →
      Keyed.Consumes get reg .map id [] [.object i] (singleton x x)) ∧
    Trace reg .map id [] (mapActions id x) (none::singleton x x)
  | .set => ∀ reg id,
    (∀ get, Keyed.Consumes get reg .set id [] [x,x] (singleton x (Keyed.canonical x))) ∧
    Trace reg .set id [] (setActions id x) (none::singleton x (Keyed.canonical x))

theorem round_all (x : V) (b : Container) : Round x b := by
  cases b with
  | map => exact fun reg id => ⟨fun get i => map_constructor get i x,map_round_trip reg id x⟩
  | set => exact fun reg id => ⟨fun get => set_constructor get x,set_round_trip reg id x⟩

def Block.ok (g : Scope) (b : Block) := (read g b.key).isSome

def Block.Correct (g : Scope) (b : Block) :=
  ∃ slot, read g b.key = some slot ∧ ∀ choose, Round (slot.value choose) b.kind

theorem Block.correct {g : Scope} {b : Block} (ok : b.ok g = true) : b.Correct g := by
  unfold Block.ok at ok
  cases found : read g b.key with
  | none => rw [found] at ok;cases ok
  | some s => exact ⟨s,found,fun choose => round_all (s.value choose) b.kind⟩
end JsProof.Test262.KeyedValid
