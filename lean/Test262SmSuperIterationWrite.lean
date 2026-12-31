import Test262SmSuperIterationRead

/-!
An ordinary missing prop on the super base allows creation and update on this. Every other cell, including the current enumeration source or array iterator, remains unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperIteration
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

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

structure Written (h : Store) (home recv : Nat) (field : String) (v : V) (t : Store) : Prop where
  ref : SuperRef.resolve home (constant (.object recv)) (constant (str field)) h =
    some (.normal (SmSuperAbsent.reference field (.object recv)),h)
  success : ∀ call : Calls Unit,
    Set call h 0 (key field) v (.object recv) h.nodes.length (.normal true,t)
  eval : ∀ strict, Assignment.Executes (SmSuperRefusal.action strict home recv field v) h (.normal v,t)
  frame : ∀ i, i ≠ recv → t.node i = h.node i

theorem written {h t : Store} {home recv : Nat} {o : Object} {field : String} {v : V}
    (found : h.node home = some o) (linked : o.prototype = some 0)
    (root : h.node 0 = some FunctionNew.root) (vacant : FunctionNew.root.own (key field) = none)
    (target : WriteData h (key field) v (.object recv) (.normal true,t)) :
    Written h home recv field v t := by
  let p := SmSuperAbsent.reference field (.object recv)
  have ref : SuperRef.resolve home (constant (.object recv)) (constant (str field)) h =
      some (.normal p,h) :=
    SuperRef.resolved.mpr ⟨h,o,rfl,rfl,found,congrArg Prototypes.encode linked.symm⟩
  have set (call : Calls Unit) : Set call h 0 (key field) v (.object recv) h.nodes.length
      (.normal true,t) :=
    ⟨none,Search.mono (.missing (n:=0) root vacant rfl) (Heap.node_lt root),.absent target⟩
  have put (s : Bool) : SuperRef.put hooks s h p v = some (.normal (),t) :=
    SuperRef.put_iff.mpr (.normal (x:=0) (t:=h) rfl
      (.normal (x:=key field) (t:=h) rfl ⟨_,set deny,by cases s <;> rfl⟩))
  refine ⟨ref,set,fun s => Assignment.normal_iff.mpr ⟨p,h,h,ref,rfl,put s⟩,?_⟩
  intro i ne
  cases target <;> exact Heap.node_setNode_other _ ne _

def loopAssign (strict : Bool) (home recv : Nat) (v : V) (h : Store) : Option Store := do
  let (.normal _,t) ← Assignment.run (SmSuperRefusal.action strict home recv "prop" v) h | none
  pure t

structure Hit (h : Store) (home recv i : Nat) (v : V) (t : Store) : Prop where
  write : Written h home recv "prop" v t
  read : Get deny t recv (key "prop") (.object recv) 1 (.normal v,t)
  count : SmClassLoop.Advance i 2

theorem Hit.run {h home recv i v t} (hit : Hit h home recv i v t) (strict : Bool) :
    loopAssign strict home recv v h = some t :=
  repack (Assignment.run_iff.mpr (hit.write.eval strict)) rfl

end JsProof.Test262.SmSuperIteration
