import Test262ArrayFlatRealm

/-!
The mapper receives value, index, receiver. Ordinary strict callbacks keep
the supplied thisArg. Bound callbacks use the captured object in either mode.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

inductive Body where
  | empty
  | fixed (captured : V)
  | multiplied (scale : Nat) (nested : Bool)
  | arrayThis
  | abort (count : Bool)

def Body.run (body : Body) (h : Memory) (self x : V) : Option Reply := do
  match body with
  | .empty => return (.normal .undef,h)
  | .fixed captured => return (.normal captured,h)
  | .abort false => return ArrayCopy.raise ArrayCopy.testProto h
  | .abort true =>
    let _ ← readVar h "callcount"
    let (_,t) ← IteratorMutate.increment h global (key "callcount")
    return ArrayCopy.raise ArrayCopy.testProto t
  | .arrayThis =>
    let (v,t) ← build h [self]
    return (.normal v,t)
  | .multiplied scale nested =>
    let .primitive (.number a) := x | none
    let b := Value.primitive (.number (← product a (.ofNat scale)))
    if nested then
      let (inner,t) ← build h [b]
      let (outer,u) ← build t [inner]
      return (.normal outer,u)
    let (v,t) ← build h [x,b]
    return (.normal v,t)

def Body.apply (body : Body) (h : Memory) (arg : ArrayCallback.Invocation) : Option Reply := do
  let [x,_,.object _] := arg.args | none
  body.run h arg.thisArg x

theorem invoked (b : Body) (h : Memory) (cb thisArg x : V) (src i : Nat) :
    b.apply h (Objects.ArrayFlat.Mapper.args ⟨cb,thisArg⟩ src i x) =
      b.run h thisArg x := rfl

theorem bound (h : Memory) (captured cb thisArg x : V) (src i : Nat) :
    Body.apply (.fixed captured) h (Objects.ArrayFlat.Mapper.args ⟨cb,thisArg⟩ src i x) =
      some (.normal captured,h) := rfl

theorem this_preserved {h t cb thisArg x src i v}
    (ok : Body.apply .arrayThis h (Objects.ArrayFlat.Mapper.args ⟨cb,thisArg⟩ src i x) =
      some (.normal v,t)) : build h [thisArg] = some (v,t) := by
  rw [invoked,Body.run] at ok
  obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
  cases ok
  exact made

theorem count_before_throw {h cb thisArg x src i z}
    (ok : Body.apply (.abort true) h
      (Objects.ArrayFlat.Mapper.args ⟨cb,thisArg⟩ src i x) = some z) :
    ∃ n t, IteratorMutate.increment h global (key "callcount") = some (n,t) ∧
      z = ArrayCopy.raise ArrayCopy.testProto t := by
  rw [invoked,Body.run] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,hit,rfl⟩

def Callback.setup (alias strict : Bool) (h : Memory) (c : Callback) :
    Option (V × Body × Memory) := do
  let (i,t) := h.allocate ArrayAt.fn
  match c with
  | .bound receiver =>
    guard (checkedField t i (key "bind") (.object bindFn))
    let (.object j,u) ← receiver.one alias t | none
    let (f,s) := u.allocate ArrayAt.fn
    return (.object f,.fixed (.object j),s)
  | .strictThis =>
    guard strict
    return (.object i,.arrayThis,t)
  | .pair n => return (.object i,.multiplied n false,t)
  | .nested n => return (.object i,.multiplied n true,t)
  | .abort count => return (.object i,.abort count,t)

theorem strict_required (alias : Bool) (h : Memory) :
    Callback.setup alias false h .strictThis = none := rfl

def First.setup (alias strict : Bool) (h : Memory) : First → Option (V × Body × Memory)
  | .plain x => do
    let (v,t) ← x.one alias h
    return (v,.empty,t)
  | .mapper body => body.setup alias strict h

def numbers : Objects.Strings.Ops State :=
  let a := ArrayZero.numbers .array
  {a with conversion := {a.conversion with
    callable := fun _ f => decide (f = .object valueFn ∨ f = .object textFn)
    call := fun h fn self args => do
      let .object i := self | none
      let o ← h.node i
      guard (decide (args = [] ∧ o = plain))
      if fn = .object valueFn then return (.normal self,h)
      guard (decide (fn = .object textFn))
      return (.normal (str "[object Object]"),h)}}

def convert (h : Memory) (v : V) :=
  (Objects.Strings.toNumber numbers h v).map (Outcome.map ArraySearch.truncate)

theorem coerced {h v r} (ok : convert h v = some r) :
    ∃ z, Objects.Strings.Coerced numbers h v .number numbers.codec.asNumber z ∧
      z.map ArraySearch.truncate = r := by
  obtain ⟨z,hit,eq⟩ := Assign.map_some ok
  exact ⟨z,Objects.Strings.coerce_iff.mp hit,eq⟩

def callable (h : Memory) : V → Bool
  | .object i => (h.node i).any fun o => decide (o.prototype = some functionProto)
  | _ => false

def isArray (h : Memory) (id : Nat) : Option (Outcome State Bool) := do
  let _ ← h.node id
  return (.normal (h.extra.destinations.contains id || id == arrayProto),h)

def species : ArraySpecies.Ops State := {IteratorCells.species with isArray := isArray}

def engine (b : Body) : Objects.ArrayFlat.Ops State where
  isArray := isArray
  callback :=
    {base := ArraySearch.ordinary IteratorCells.invoke ArrayBorrow.box convert
     callable := callable
     invoke := b.apply
     allocate := ArraySpecies.create species
     create := ArrayFrom.arrayDefine}

theorem skips_constructor {h id} (no : isArray h id = some (.normal false,h)) (n : Nat) :
    ArraySpecies.create species h id n = IteratorCells.arrayTarget h (some n) :=
  ArraySpecies.non_array (ops:=species) no n
end JsProof.Test262.ArrayFlat
