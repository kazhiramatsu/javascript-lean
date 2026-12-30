import Test262SmArraySubclassPrefix
import Test262SmSuperDispatchForward
import ObjectLineage

/-!
The class extends the builtin constructor. The default derived constructor forwards [1] and its own newTarget to Array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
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

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


def subclass (c : String) := TargetSuper.fresh ⟨8,some 4⟩ c 0 SmArrayTarget.start
def initial (c : String) := ((subclass c).allocate (image 4 0)).2

def child (c : String) := TargetSuper.constructor c 0 8 10
def shared := TargetSuper.proto (some 4) 11

structure Stable (c : String) (h : Store) : Prop where
  root : h.node 0 = some FunctionNew.root
  arrays : h.node 4 = some SmArrayTarget.arrayPrototype
  iter : h.node 6 = some SmSuperSpread.iteratorProto
  base : h.node 8 = some SmArrayTarget.builtin
  proto : h.node 10 = some shared
  ctor : h.node 11 = some (child c)

variable {c : String} {h t : Store}

theorem created (c : String) :
    TargetSuper.extendsFrom SmArrayTarget.start 8 4 ∧
    (child c).prototype = some 8 ∧ shared.prototype = some 4 ∧
    Stable c (initial c) ∧ SmSuperSpread.array (subclass c) [] = some (12,initial c) :=
  ⟨TargetSuper.heritage rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem Stable.framed (ok : Stable c h)
    (same : ∀ i o, i < 12 → h.node i = some o → t.node i = some o) :
    Stable c t :=
  ⟨same _ _ (by decide) ok.root,same _ _ (by decide) ok.arrays,
    same _ _ (by decide) ok.iter,same _ _ (by decide) ok.base,
    same _ _ (by decide) ok.proto,same _ _ (by decide) ok.ctor⟩

theorem Stable.allocated (ok : Stable c h) (o : Object) :
    Stable c (h.allocate o).2 :=
  ok.framed fun _ _ _ hit => Heap.allocate_preserves hit o

theorem Stable.changed (ok : Stable c h) {i : Nat} (late : 12 ≤ i) (o : Object) :
    Stable c (h.setNode i o) := by
  apply ok.framed
  intro j a before seen
  exact (Heap.node_setNode_other h (Nat.ne_of_lt (Nat.lt_of_lt_of_le before late)) o).trans seen

def read : SmArrayTarget.Lookup := fun s newTarget =>
  Objects.get deny s newTarget (key "prototype") (.object newTarget) 1

theorem Stable.read (ok : Stable c h) :
    Get deny h 11 (key "prototype") (.object 11) 1 (.normal (.object 10),h) :=
  ⟨_,.own ok.ctor rfl,.data⟩

def construct : Build := fun h f xs nt => do
  let (.normal i,t) ← create read h f xs nt | none
  pure (i,t)

def plan : SmSuperDispatch.Plan := ⟨11,fun f => if f = 8 then some true else none,construct⟩

def grow (h : Store) := (h.allocate (image 10 1)).2

structure Made (h : Store) : Prop where
  selected : SmSuperDispatch.Resolves plan ⟨h,none⟩ 8 true
  reads : Get deny h 11 (key "prototype") (.object 11) 1 (.normal (.object 10),h)
  forwarded : Invoked plan .implicit [num 1] 11 ⟨h,none⟩ (.normal h.nodes.length,⟨grow h,none⟩)
  allocated : SmArrayTarget.Allocated h 10 1 h.nodes.length (grow h)

theorem Stable.make (ok : Stable c h) : Made h := by
  have choice : SmSuperDispatch.Resolves plan ⟨h,none⟩ 8 true := ⟨_,ok.ctor,rfl,rfl⟩
  have seen : SmArraySubclass.read h 11 = some (.normal (.object 10),h) :=
    get_iff.mp ok.read
  obtain ⟨build,fresh⟩ := create_ok (n:=some 1) seen (by decide)
  have called : plan.construct h 8 [num 1] 11 = some (h.nodes.length,grow h) :=
    repack build rfl
  exact ⟨choice,ok.read,SmSuperDispatch.forwards choice called .implicit,fresh⟩

end JsProof.Test262.SmArraySubclass
