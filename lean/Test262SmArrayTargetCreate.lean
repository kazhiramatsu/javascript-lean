import Test262SmTargetCall
import ObjectProxyQueries
import ObjectProxyInvoke

/-!
Forwarded Array construction starts by reading the supplied newTarget's prototype. Empty input and a single exact length use distinct Array constructor branches.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArrayTarget
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

-- Extend the pristine array iterator realm with the Array constructor
-- and push. The normal length property of Array.prototype matters when
-- a child inherits from it.
def arrayPrototype :=
  (((SmSuperSpread.arrayProto.put (key "constructor") (.data (.object 8) true false true)).put
    (key "push") (.data (.object 9) true false true)).put lengthKey (Arrays.lengthDesc 0 true))
def builtin := fn 1 "Array" 1 [link 4 false]
def start :=
  let base := SmSuperSpread.initial.setNode 4 arrayPrototype
  ((base.allocate builtin).2.allocate (fn 1 "push" 1)).2

theorem realm : start.node 4 = some arrayPrototype ∧ start.node 8 = some builtin ∧
    Get deny start 8 (key "prototype") (.object 8) 1 (.normal (.object 4),start) ∧
    Get deny start 4 (key "push") (.object 4) 1 (.normal (.object 9),start) :=
  ⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def args : Option Nat → List V
  | none => []
  | some n => [num n]

def size (length : Option Nat) := length.getD 0
def image (proto n : Nat) := Arrays.build (some proto) n []

theorem contents (proto : Nat) {n : Option Nat} (small : size n ≤ Arrays.maxLength) :
    Arrays.Constructs (some proto) (args n) (some (image proto (size n))) := by
  cases n with
  | none => exact Arrays.construct_iff.mp rfl
  | some n => exact .length (Arrays.asLength_natural small)

theorem layout (proto n : Nat) (small : n ≤ Arrays.maxLength) :
    (image proto n).prototype = some proto ∧
    Arrays.lengthOf (image proto n) = some (n,true) ∧
    ∀ k, k ≠ lengthKey → (image proto n).own k = none := by
  refine ⟨rfl,Arrays.build_length _ _ small,?_⟩
  intro k other
  change (if k = lengthKey then some (Arrays.lengthDesc n true) else none) = none
  rw [ite_eq_right other]

abbrev Lookup := Store → Nat → Option (Outcome Unit V)

-- Only constructors with an object-valued prototype enter this profile.
def create (read : Lookup) : BoundForward.Build Unit := fun h target xs newTarget => do
  guard (target = 8)
  let (.normal (.object proto),t) ← read h newTarget | none
  let o ← Arrays.construct (some proto) xs
  let (i,u) := t.allocate o
  pure (.normal i,u)

structure Allocated (h : Store) (proto n i : Nat) (t : Store) : Prop where
  fresh : h.node i = none
  node : t.node i = some (image proto n)
  prototype : (image proto n).prototype = some proto
  length : Arrays.lengthOf (image proto n) = some (n,true)
  absent : ∀ k, k ≠ lengthKey → (image proto n).own k = none
  kept : ∀ j o, h.node j = some o → t.node j = some o

theorem create_ok {read : Lookup} {h : Store} {newTarget proto : Nat} {n : Option Nat}
    (seen : read h newTarget = some (.normal (.object proto),h)) (small : size n ≤ Arrays.maxLength) :
    let t := (h.allocate (image proto (size n))).2
    create read h 8 (args n) newTarget = some (.normal h.nodes.length,t) ∧
    Allocated h proto (size n) h.nodes.length t := by
  intro t
  have shape := layout proto (size n) small
  refine ⟨?_,h.allocate_fresh (image proto (size n)),h.node_allocate _,shape.1,shape.2.1,shape.2.2,
    fun _ _ old => Heap.allocate_preserves old _⟩
  exact repack (x:=()) rfl (repack seen (repack (contents proto small).run rfl))

end JsProof.Test262.SmArrayTarget
