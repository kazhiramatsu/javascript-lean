import Test262SmSuperAbsentRead

/-!
Read the super reference against the home object's parent with the original receiver. The call and the subsequent GetV fail after a successful undefined result, independently of every user-supplied call operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAbsent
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


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

def reference (name : String) (recv : V) : SuperRef.Pending :=
  ⟨.object 0,str name,recv⟩
def location (name : String) (recv : V) : SuperRef.Location :=
  ⟨.object 0,key name,recv⟩
def invoke (ops : Invocation.Operations Unit) (t : Store) (fn recv : V) :=
  Invocation.apply ops t recv [] fn

structure Lookup (h : Store) (home : Nat) (recv : V) (name : String) : Prop where
  resolved : SuperRef.resolve home (constant recv) (constant (str name)) h =
    some (.normal (reference name recv),h)
  absent : Get deny h 0 (key name) recv h.nodes.length (.normal .undef,h)
  read : SuperRef.Read hooks h (reference name recv) (.normal (location name recv,.undef),h)
  value : SuperRef.evaluate hooks home (constant recv) (constant (str name)) h =
    some (.normal .undef,h)
  failedCall : ∀ ops, SuperRef.call hooks home (constant recv) (constant (str name)) (invoke ops) h =
    some (.typeError,h)
  invalid : ∀ ops : Invocation.Operations Unit, Invocation.Applied ops h recv [] .undef (.typeError,h)
  failedNext : ∀ (ops : Invocation.Operations Unit) k, Invocation.Retrieved ops h .undef k (.typeError,h)

theorem missing {h : Store} {home : Nat} {o : Object} (recv : V) (k : Missing)
    (receiver : h.node home = some o) (proto : o.prototype = some 0)
    (root : h.node 0 = some FunctionNew.root) : Lookup h home recv k.name := by
  have gone : FunctionNew.root.own (key k.name) = none := by cases k <;> rfl
  have noneFound : Search h 0 (key k.name) 1 none := .missing root gone rfl
  have search : Get deny h 0 (key k.name) recv h.nodes.length (.normal .undef,h) :=
    ⟨none,noneFound.mono (Heap.node_lt root),.absent⟩
  have resolved : SuperRef.resolve home (constant recv) (constant (str k.name)) h =
      some (.normal (reference k.name recv),h) :=
    SuperRef.resolved.mpr ⟨h,o,rfl,rfl,receiver,congrArg Prototypes.encode proto.symm⟩
  have read : SuperRef.read hooks h (reference k.name recv) =
      some (.normal (location k.name recv,.undef),h) :=
    SuperRef.normal_read.mpr ⟨0,h,key k.name,h,rfl,rfl,search,rfl⟩
  refine ⟨resolved,search,SuperRef.read_iff.mp read,?_,?_,?_,?_⟩
  · unfold SuperRef.evaluate
    rw [resolved]
    change Compound.chain (SuperRef.read hooks h (reference k.name recv)) _ = _
    rw [read]; rfl
  · intro ops
    unfold SuperRef.call
    rw [resolved]
    change Compound.chain (SuperRef.read hooks h (reference k.name recv)) _ = _
    rw [read]; rfl
  · exact fun _ => .invalid (by intros i bad;cases bad)
  · exact fun _ _ => .nullish (.inl rfl)

def ops : Invocation.Operations Unit where
  realm := hooks.realm
  get h i k recv := Objects.get deny h i k recv h.nodes.length
  callable _ _ := false
  call _ _ _ _ := none

def call (home : Nat) (recv : V) (k : Missing) :=
  SuperRef.call hooks home (constant recv) (constant (str k.name)) (invoke ops)
def follow (home : Nat) (recv : V) (k : Missing) (last : String) : Expression Unit :=
  fun h => Compound.chain (SuperRef.evaluate hooks home (constant recv) (constant (str k.name)) h)
    fun base t => Invocation.getV ops t base (key last)

theorem Lookup.chain {h home recv k} (r : Lookup h home recv (Missing.name k)) (last : String) :
    follow home recv k last h = some (.typeError,h) := by
  rw [follow,r.value]
  exact Invocation.getV_iff.mpr (r.failedNext ops (key last))

end JsProof.Test262.SmSuperAbsent
