import ObjectCompoundEnv
import Test262ObjectValues

/-!
ECMA-262 (2025) §§9.1.1.2.1 and 14.11. Resolve every admitted with lookup using ObjectCompoundEnv. The global object environment record and the with record share a binding object but differ in the mask flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open Objects
open JsProof.Objects.Compound.Env
open GeneratorMeta (V key num flag ascii)

structure Frame where
  localV : Option V
  count : Nat

abbrev Store := Heap Frame

/-- Projection onto identifiers used by the admitted with bodies. The
realm has no inherited descriptors for these names. Global var v is a
writable own data property. Lexical count is not a global property.
Symbol 0 is the well-known Symbol.unscopables in this projection. -/
def heap (blocked : Bool) (global : V) (localV : Option V) (count : Nat) : Store :=
  let globalObject : Objects.Object := { properties := [
    (key "v",.data global true true false),(.symbol 0,.fresh (.object 1)),
    (key "assert",.data (.object 2) true true false),
    (key "undefined",.data .undef false false false)] }
  let mask : Objects.Object := { properties := [(key "v",.fresh (flag blocked))] }
  ⟨[globalObject,mask,{}],⟨localV,count⟩⟩

def frameLoad (h : Store) : Nat → Option V
  | 0 => h.extra.localV
  | 1 => some (num h.extra.count)
  | _ => none

def withLocal (h : Store) (localV : Option V) : Store :=
  { h with extra := { h.extra with localV } }

def frameStore (h : Store) (i : Nat) (v : V) : Option (Outcome Frame Unit) := do
  guard (i == 0 && h.extra.localV.isSome)
  return (.normal (),withLocal h (some v))

def scope (name : String) : Context Frame where
  name := ascii name
  strict := false
  unscopables := 0
  calls := fun _ _ _ h => (.throwValue .undef,h)
  load := frameLoad
  store := frameStore
  referenceError := fun h => (.undef,h)

def chainFor (inside : Bool) (i : Nat) : List Record :=
  let rest := [Record.frame i,.object 0 false]
  if inside then .object 0 true :: rest else rest

def lookup (inside : Bool) (h : Store) : Option (Record × V × Store) := do
  let (.normal ref,t) ← resolve (scope "v") h (chainFor inside 0) | none
  let (.normal (owner,v),u) ← read (scope "v") t ref | none
  return (owner,v,u)

def put (inside : Bool) (v : V) (h : Store) : Option (Record × Store) := do
  let (.normal (some ref),t) ← resolve (scope "v") h (chainFor inside 0) | none
  let (.normal (),u) ← write (scope "v") t ref v | none
  return (ref,u)

def direct (h : Store) : Option V := do
  let (.normal v,_) ← getBinding (scope "v") h 0 | none
  return v

def bump (inside : Bool) (h : Store) : Option Store := do
  let (.normal (some (.frame 1)),t) ← resolve (scope "count") h (chainFor inside 1) | none
  return { t with extra := { t.extra with count := t.extra.count+1 } }

theorem same_object_different_mask (g : V) (x : Option V) (n : Nat) :
    let h := heap true g x n
    has (scope "v") h (.object 0 true) = some (.normal false,h) ∧
      has (scope "v") h (.object 0 false) = some (.normal true,h) ∧
      direct h = some g :=
  ⟨rfl,rfl,rfl⟩

theorem pass_through (g : V) (n : Nat) (inside : Bool) :
    lookup inside (heap true g none n) =
      some (.object 0 false,g,heap true g none n) := by
  cases inside <;> rfl

theorem local_read (g x : V) (n : Nat) (inside : Bool) :
    lookup inside (heap true g (some x) n) =
      some (.frame 0,x,heap true g (some x) n) := by
  cases inside <;> rfl

theorem local_write (g x y : V) (n : Nat) :
    put true y (heap true g (some x) n) = some (.frame 0,heap true g (some y) n) :=
  rfl

theorem unblocked (g x : V) (n : Nat) :
    lookup true (heap false g (some x) n) =
      some (.object 0 true,g,heap false g (some x) n) := rfl

theorem count_is_lexical (g : V) (x : Option V) (n : Nat) (blocked inside : Bool) :
    bump inside (heap blocked g x n) = some (heap blocked g x (n+1)) := by
  cases inside <;> rfl

theorem visible_helpers (g : V) (x : Option V) (n : Nat) (blocked : Bool) :
    let h := heap blocked g x n
    has (scope "assert") h (.object 0 true) = some (.normal true,h) ∧
    has (scope "undefined") h (.object 0 true) = some (.normal true,h) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.AsyncWithMask
