import Test262EnumerateInput

/-!
Array result projections admit only present own data cells. A comparison
reads both lengths and then the same indices in order. No getter is silently
replaced by a primitive value. Array branding is checked separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def data (o : Object) (k : Key) : Option V :=
  match o.own k with
  | some (.data v ..) => some v
  | _ => none

def arrayId (h : World) (v : V) : Option ObjectId := do
  let .object i := v | none
  guard (h.extra.arrays.contains i)
  return i

def arrayNode (h : World) (v : V) : Option Object := do h.node (← arrayId h v)

def length (h : World) (v : V) : Option V := do data (← arrayNode h v) Assign.lengthKey

def isArray (h : World) : V → Bool
  | .object i => h.extra.arrays.contains i
  | _ => false

def atIndex (h : World) (v : V) (n : Nat) : Option V := do
  guard (n < Arrays.maxLength)
  data (← arrayNode h v) (Assign.indexKey n)

def follow (h : World) (v : V) : List Nat → Option V
  | [] => some v
  | i::rest => do follow h (← atIndex h v i) rest

def Path.eval (h : World) (p : Path) : Option V := do follow h (← lookup h p.root) p.indices

def View.eval (h : World) : View → Option V
  | .read p => p.eval h
  | .length p => do Enumerate.length h (← p.eval h)
  | .isArray p => do return flag (Enumerate.isArray h (← p.eval h))
  | .instance p => do
    let o ← arrayNode h (← p.eval h)
    guard (o.prototype = some 0)
    return flag true
  | .own p k => do
    let o ← arrayNode h (← p.eval h)
    guard ((o.own (key "hasOwnProperty")).isNone)
    return flag (o.own k).isSome
  | .extensible p => do
    let i ← arrayId h (← p.eval h)
    let (.normal b,_) ← Integrity.ordinary.extensible h i | none
    return flag b
  | .integrity p frozen => do
    let i ← arrayId h (← p.eval h)
    let lvl := if frozen then Integrity.Level.frozen else .sealed
    let (.normal b,_) ← Integrity.run Integrity.ordinary h i (.check lvl) | none
    return flag b

def same (h : World) (value : V) (expected : Atom) : Option World := do
  let v ← expected.eval h
  guard (Properties.same value v)
  return emit h (.same value v)

def valuesAt (o : Object) (start : Nat) : Nat → Option (List V)
  | 0 => some []
  | n+1 => do return (← data o (Assign.indexKey start)) :: (← valuesAt o (start+1) n)

def dense (h : World) (v : V) : Option (List V) := do
  let o ← arrayNode h v
  let (n,_) ← Arrays.lengthOf o
  guard (n ≤ o.properties.length)
  valuesAt o 0 n

def compare (h : World) (v : V) (rhs : Input) : Option World := do
  let (right,t) ← rhs.eval h
  let expected ← dense t right
  let actual ← dense t v
  guard (decide (actual = expected))
  return emit t (.compare actual expected)

def firsts (h : World) : List V → Option (List V)
  | [] => some []
  | x::xs => do return (← atIndex h x 0) :: (← firsts h xs)

def mapKeys (h : World) (i : ObjectId) : Option (ObjectId × World) := do
  let vs ← dense h (.object i)
  Objects.Enumerate.create factory h (← firsts h vs)

theorem data_read {h : World} {i o k v} (node : h.node i = some o)
    (read : data o k = some v) :
    ∀ call, Get call h i k (.object i) 1 (.normal v,h) := by
  intro call
  rw [data] at read
  cases own : o.own k with
  | none => rw [own] at read; cases read
  | some d =>
    rw [own] at read
    cases d with
    | accessor _ _ _ _ => cases read
    | data _ _ _ _ => cases read; exact ⟨_,Search.own node own,Objects.Read.data⟩

theorem firsts_length {h : World} {xs ys} (ok : firsts h xs = some ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [firsts] at ok
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨_,tail,last⟩ := unpack ok
    cases last
    exact congrArg Nat.succ (ih tail)
end JsProof.Test262.Enumerate
