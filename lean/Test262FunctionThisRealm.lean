import ObjectHasInstance
import Test262ForwardReceiver
import Test262ForwardFailureSyntax

/-! Disjoint projections for two pristine realms. An ordinary object
literal always uses the caller's Object.prototype. Primitive boxing
uses the invoked callee's realm. An Array constructor passed to apply
has length 1 and no property "0" on its initial prototype chain. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionThis
open Objects
open ForwardFailure (Home)
open DescriptorScripts (Store V prototypeKey)
open BoundInvocation (deny read)

inductive Family where
  | object | boolean | number | string
  deriving Repr, Lean.ToExpr, DecidableEq

def offset : Home → Nat
  | .here => 0
  | .other => 10

def slot : Family → Nat
  | .object => 0
  | .boolean => 2
  | .number => 4
  | .string => 6

def proto (r : Home) (k : Family) : ObjectId := offset r + slot k
def ctor (r : Home) (k : Family) : ObjectId := proto r k + 1
def global (r : Home) : ObjectId := offset r + 8
def array (r : Home) : ObjectId := offset r + 9
def target : ObjectId := 20
def constructorKey := Key.string (Assignments.ascii "constructor")

def prototype (r : Home) (k : Family) : Object :=
  { prototype := match k with | .object => none | _ => some (proto r .object)
    properties := [(constructorKey,.data (.object (ctor r k)) true false true)] }

def constructorNode (r : Home) (k : Family) : Object :=
  { prototype := some (proto r .object)
    properties := [(prototypeKey,.data (.object (proto r k)) false false false)] }

def intrinsics (r : Home) : List Object :=
  [prototype r .object, constructorNode r .object,
   prototype r .boolean, constructorNode r .boolean,
   prototype r .number, constructorNode r .number,
   prototype r .string, constructorNode r .string,
   {prototype := some (proto r .object)},
   {prototype := some (proto r .object),properties :=
      [(Assign.lengthKey,.data (.primitive (.number (.ofNat 1))) false false true)]}]

def initial : Store :=
  ⟨intrinsics .here ++ intrinsics .other ++ [{prototype := none}],{}⟩

def wrapperProto (r : Home) : V → Option ObjectId
  | .primitive (.flag _) => some (proto r .boolean)
  | .primitive (.number _) => some (proto r .number)
  | .primitive (.text _) => some (proto r .string)
  | _ => none

def box (r : Home) : Assign.Boxing DescriptorScripts.State :=
  Assign.freshBox (wrapperProto r) ForwardReceiver.remember

-- The only exposed constructors are the four families of each realm.
def operators : HasInstance.Ops DescriptorScripts.State where
  callable := fun _ i => (i ≤ 17 && i % 2 == 1 && i != 9)
  target := fun _ _ => none
  delegate := fun _ _ _ => none
  prototype := fun h i => Objects.get deny h i prototypeKey (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

theorem active (r : Home) (k : Family) : operators.callable initial (ctor r k) = true := by
  cases r <;> cases k <;> rfl

theorem distinct_roots (a b : Family) : proto .here a ≠ proto .other b := by
  cases a <;> cases b <;> decide

theorem distinct_constructors (a b : Family) : ctor .here a ≠ ctor .other b := by
  cases a <;> cases b <;> decide

theorem distinct_globals : global .here ≠ global .other := by decide

theorem reads_prototype (r : Home) (k : Family) :
    operators.prototype initial (ctor r k) = some (.normal (.object (proto r k)),initial) := by
  cases r <;> cases k <;> rfl

theorem reads_constructor (r : Home) (k : Family) :
    read initial (proto r k) constructorKey = some (.object (ctor r k)) := by
  cases r <;> cases k <;> rfl

def arrayArgs : FunctionDispatch.ListFrom DescriptorScripts.State :=
  fun h i => do
    guard (i == array .here)
    let n ← read h i Assign.lengthKey
    guard (Test262.Properties.same n (.primitive (.number (.ofNat 1))))
    let v ← read h i (Assign.indexKey 0)
    return (.normal [v],h)

theorem array_initial :
    arrayArgs initial (array .here) = some (.normal [.undef],initial) := rfl

theorem array_read {h t vs}
    (ok : arrayArgs h (array .here) = some (.normal vs,t)) :
    t = h ∧ read h (array .here) Assign.lengthKey = some (.primitive (.number (.ofNat 1))) ∧
      ∃ v, read h (array .here) (Assign.indexKey 0) = some v ∧ vs = [v] := by
  obtain ⟨_,first⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨n,length,more⟩ := Assign.bind_some_iff.mp first
  obtain ⟨one,tail⟩ := DescriptorScripts.guard_then.mp more
  obtain ⟨v,item,eq⟩ := Assign.bind_some_iff.mp tail
  cases eq
  cases (Test262.Properties.same_iff _ _).mp one
  exact ⟨rfl,length,v,item,rfl⟩

end JsProof.Test262.FunctionThis
