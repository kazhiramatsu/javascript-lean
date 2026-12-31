import Test262SmTypedShellRealm
import Test262TypedArrayIndexRealmName
import Test262SmTypedSetGate

/-!
Resolve the two native prototype links. Materialize each accessor descriptor, keeping the same getter identity for get.name and get.call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAccessor
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open TypedArrayInstances (Getter)
open TypedArrayFamily (Side parentNode)
open TypedArrayBrands (Member Entry resolve)
open IntrinsicOwn (Fresh Reads getOwnDescriptor materialize)
open SmTypedShell (realm)
open GeneratorMeta (fn hidden)

-- The shell projects one concrete constructor, its prototype and their
-- abstract parents to positions 10,9,2,3. The relationship is identical
-- for the two native constructors used by the scripts.
structure Roots (e : Element) : Prop where
  typed : SmTypedShell.Bound ⟨e,false⟩
  base : (SmTypedShell.ctorPrototype ⟨e,false⟩).prototype = some 3
  abstractCtor : Reads (realm ⟨e,false⟩) 3 (key "constructor") (.object 2)
  proto : Reads (realm ⟨e,false⟩) 2 (key "prototype") (.object 3)

theorem roots (e : Element) : Roots e :=
  ⟨SmTypedShell.bound _,rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

inductive Access where
  | species
  | proto (g : Getter)
  deriving Lean.ToExpr

def Access.owner : Access → Side
  | .species => .constructor
  | .proto _ => .prototype

def Access.member : Access → Member
  | .species => .species
  | .proto g => g.key

def Access.entry : Access → Entry
  | .species => ⟨2,.species,"[Symbol.species]",0,.identity⟩
  | .proto g => g.entry

def Access.desc (x : Access) : Descriptor := .accessor (some x.entry.id) none false true
def Access.property (x : Access) := TypedArrayProperties.propertyKey x.member

theorem installed (x : Access) :
    resolve x.entry.site x.entry.key = some x.entry ∧
    TypedArrayFamily.shared x.owner x.member = some x.desc ∧
    x.entry.method.name = "get " ++ x.entry.key ∧ x.entry.arity = 0 := by
  cases x with
  | species => exact ⟨rfl,rfl,rfl,rfl⟩
  | proto g => cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Restrict the ordinary heap to the chosen holder (1), Function.prototype
-- (2), its call function (3), and the entry in the common intrinsic table.
def fieldHeap (x : Access) : Store :=
  let base : Store := ⟨[{},parentNode x.owner x.member,
    fn 0 "" 0 [hidden "call" (.object 3) true],fn 2 "call" 1] ++
    List.replicate (x.entry.id - 4) ({} : Objects.Object),()⟩
  (base.allocate (fn 2 x.entry.method.name x.entry.arity)).2

theorem entries (x : Access) :
    (fieldHeap x).node 1 = some (parentNode x.owner x.member) ∧
    (fieldHeap x).node x.entry.id = some (fn 2 x.entry.method.name x.entry.arity) ∧
    (fieldHeap x).node 2 = some (fn 0 "" 0 [hidden "call" (.object 3) true]) := by
  cases x with
  | species => exact ⟨rfl,rfl,rfl⟩
  | proto g => cases g <;> exact ⟨rfl,rfl,rfl⟩

structure Selected (x : Access) (i : ObjectId) (t : Store) : Prop where
  descriptor : getOwnDescriptor (fieldHeap x) 1 0 x.property = some (.normal (.object i),t)
  fresh : Fresh (fieldHeap x) t 0 i x.desc
  read : Reads t i (key "get") (.object x.entry.id)
  name : Reads t x.entry.id (key "name") (str x.entry.method.name)
  call : Get deny t x.entry.id (key "call") (.object x.entry.id) 2 (.normal (.object 3),t)
  unchanged : i ≠ x.entry.id
  method : TypedArrayBrands.property {} (.object x.entry.id) (.named "name") =
    some (.returned (str x.entry.method.name))

theorem selected (x : Access) : ∃ i t, Selected x i t := by
  have hit := entries x
  obtain ⟨i,t,got,fresh⟩ := IntrinsicOwn.returned hit.1
    ((TypedArrayFamily.shared_key x.owner x.member).trans (installed x).2.1) 0
  have f := fresh.preserves hit.2.1
  refine ⟨i,t,got,fresh,fresh.read (f:=.getter) rfl,?_,?_,fresh.distinct hit.2.1,?_⟩
  · exact fun _ => ⟨_,.own f rfl,.data (w:=false) (e:=false) (c:=true)⟩
  · exact ⟨_,.parent f rfl rfl (.own (fresh.preserves hit.2.2) rfl),
      .data (w:=true) (e:=false) (c:=true)⟩
  · rw [TypedArrayBrands.property,TypedArrayBrands.method_node {} (installed x).1]
    rfl

end JsProof.Test262.SmTypedAccessor
