import Test262SmSuperDeleteRead

/-!
A missing this binding aborts before every key expression. A live receiver instead evaluates the raw expression, then throws before ToPropertyKey or deletion, for every choice of access hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDelete
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)
open SmSuperDispatch (Invoked Changed)


def referenceProto := TargetSuper.proto (some 0) 6
def referenceCtor := fn 1 "ReferenceError" 1 [link 5 false]
def intrinsic := ((SmSuperAccess.start.allocate referenceProto).2.allocate referenceCtor).2

def error : Object := {prototype:=some 5}
def after (h : Store) := (h.allocate error).2
def reference (h : Store) : V × Store := (.object h.nodes.length,after h)
def project (h : Store) : TryCatch.World := ⟨h.nodes,HarnessSelf.initial.extra⟩
def raise : TryCatch.Action := fun h => some (.thrown (.object h.nodes.length),(h.allocate error).2)

def hooks (access : Hooks Unit) : Deletion.Hooks Unit Unit :=
  ⟨access,reference,fun _ _ _ => none⟩

structure Caught (h : Store) : Prop where
  fresh : h.node h.nodes.length = none
  error : (after h).node h.nodes.length = some SmSuperDelete.error
  get : Get deny (after h) h.nodes.length (key "constructor") (.object h.nodes.length) 2
    (.normal (.object 6),after h)
  caught : TryFlow.Execution .undef raise (some (SmCaught.catchError 6)) none (project h)
    (.returned .undef,project (after h))
  kept : ∀ i o, h.node i = some o → (after h).node i = some o

theorem caught {h : Store} (hit : h.node 5 = some referenceProto) : Caught h := by
  have found (call : Calls TryCatch.State) :
      Get call (project (after h)) h.nodes.length (key "constructor") (.object h.nodes.length) 2
        (.normal (.object 6),project (after h)) :=
    ⟨_,.parent (h.node_allocate error) rfl rfl (.own (Heap.allocate_preserves hit error) rfl),.data⟩
  have success : SmCaught.catchError 6 (.object h.nodes.length) (project (after h)) =
      some (.returned .undef,project (after h)) := by
    simp only [SmCaught.catchError]
    rw [get_iff.mp (found TryCatch.calls)]
    rfl
  exact ⟨h.allocate_fresh error,h.node_allocate _,
    ⟨_,.parent (h.node_allocate error) rfl rfl (.own (Heap.allocate_preserves hit error) rfl),.data⟩,
    TryFlow.caught (x:=Objects.Value.object h.nodes.length) (t:=project (after h)) rfl success,
    fun _ _ old => Heap.allocate_preserves old _⟩

def missing : Expression Unit := fun h =>
  some (.throwValue (.object h.nodes.length),after h)

structure Unbound (h : Store) (home : Nat) : Prop where
  before : ∀ (access : Hooks Unit) (index : Expression Unit),
    Deletion.Deletes (hooks access) true (Deletion.superRef home missing index) h
      (.throwValue (.object h.nodes.length),after h)
  caught : Caught h

theorem unbound {h : Store} (ready : h.node 5 = some referenceProto) (home : Nat) :
    Unbound h home :=
  ⟨fun _ _ => Deletion.run_iff.mp (Deletion.uninitialized rfl),caught ready⟩

structure Raised (strict : Bool) (h : Store) (home : Nat) (self : V)
    (index : Expression Unit) (raw : V) (base : Option Nat) (u : Store) : Prop where
  indexFirst : index h = some (.normal raw,u)
  captured : SuperRef.resolve home (constant self) index h =
    some (.normal ⟨Prototypes.encode base,raw,self⟩,u)
  reference : Deletion.superRef (E:=Unit) home (constant self) index h =
    some (.normal (.inherited (Prototypes.encode base) raw self),u)
  rejected : ∀ access, Deletion.Deletes (hooks access) strict
    (Deletion.superRef home (constant self) index) h
    (.throwValue (.object u.nodes.length),after u)
  caught : Caught u

theorem raised {h u : Store} {home : Nat} {o : Object} {base : Option Nat}
    {index : Expression Unit} {raw : V} (strict : Bool) (self : V)
    (evaluated : index h = some (.normal raw,u))
    (hit : u.node home = some o) (link : o.prototype = base)
    (ready : u.node 5 = some referenceProto) :
    Raised strict h home self index raw base u := by
  have ref : SuperRef.resolve home (constant self) index h =
      some (.normal ⟨Prototypes.encode base,raw,self⟩,u) :=
    SuperRef.resolved.mpr ⟨h,o,rfl,evaluated,hit,congrArg Prototypes.encode link.symm⟩
  exact ⟨evaluated,ref,SuperRef.deletion.mp ref,
    fun _ => Deletion.run_iff.mp (Deletion.before_conversion (self:=self) rfl evaluated hit),
    caught ready⟩

end JsProof.Test262.SmSuperDelete
