import Test262SmSuperDepthBase
import Test262SmTargetCallRounds

/-!
The chain binding is updated only after evaluating the heritage against the old binding. Each iteration adds two fresh identities and preserves both prior chains. The loop is proved by induction on its length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open SmTargetCall (Rounds)
abbrev Height := Nat
inductive Chain (v : Text) (h : Store) : Height → Nat → Prop where
  | start (obj : h.node 0 = some FunctionNew.root)
      (proto : h.node 6 = some (root v))
      (ctor : h.node 7 = some (TargetSuper.constructor "base" 0 1 6))
      (body : h.node 8 = some (fn 1 "testChain" 0)) : Chain v h 0 6
  | layer (inside : Chain v h n parent)
      (proto : h.node p = some (emptyHome parent (p+1)))
      (ctor : h.node (p+1) = some (TargetSuper.constructor "chain" 0 (parent+1) p)) :
      Chain v h (n+1) p

def Preserves (h t : Store) := ∀ i o, h.node i = some o → t.node i = some o

variable {h t : Store} {n p : Nat} {v : Text}

theorem Chain.frame (s : Chain v h n p) (keep : Preserves h t) : Chain v t n p := by
  induction s with
  | start r b c f => exact .start (keep _ _ r) (keep _ _ b) (keep _ _ c) (keep _ _ f)
  | layer _ a b ih => exact .layer ih (keep _ _ a) (keep _ _ b)

theorem ready (v) : Chain v (seeded v) 0 6 := .start rfl rfl rfl rfl

theorem Chain.read (s : Chain v h n p) : Get deny h (p+1) proto (.object (p+1)) h.nodes.length
    (.normal (.object p),h) := by
  have got : ∃ name parent, h.node (p+1) = some (TargetSuper.constructor name 0 parent p) := by
    cases s with
    | start _ _ c _ => exact ⟨_,_,c⟩
    | layer _ _ c => exact ⟨_,_,c⟩
  obtain ⟨name,par,node⟩ := got
  have limit : 1 ≤ h.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)
  exact ⟨_,Search.mono (.own (n:=0) node rfl) limit,.data⟩

structure Current where
  heap : Store
  level : Height
  top : Nat

def Current.Valid (s : Current) (v : Text) := Chain v s.heap s.level s.top
def initial (v : Text) : Current := ⟨seeded v,0,6⟩
def next (s : Current) : Current :=
  ⟨TargetSuper.fresh ⟨s.top+1,some s.top⟩ "chain" 0 s.heap,s.level+1,s.heap.nodes.length⟩

structure Extends (s t : Current) : Prop where
  reads : TargetSuper.extendsFrom s.heap (s.top+1) s.top
  both : t = next s
  freshHome : s.heap.node t.top = none
  freshCtor : s.heap.node (t.top+1) = none
  prototype : t.heap.node t.top = some (emptyHome s.top (t.top+1))
  constructorLink : t.heap.node (t.top+1) = some (TargetSuper.constructor "chain" 0 (s.top+1) t.top)
  preserved : Preserves s.heap t.heap
  count : t.level = s.level+1
  allocation : t.heap.nodes.length = s.heap.nodes.length+2

theorem layer {s : Current} (ok : s.Valid v) : Extends s (next s) ∧ (next s).Valid v := by
  obtain ⟨a,b,c,d,e⟩ := TargetSuper.materialized ⟨s.top+1,some s.top⟩ "chain" 0 s.heap
  have size : (next s).heap.nodes.length = s.heap.nodes.length+2 := by
    change ((s.heap.nodes ++ [_]) ++ [_]).length = _
    rw [List.length_append,List.length_append]
    rfl
  have extendsOk := TargetSuper.heritage (get_iff.mp (Chain.read ok))
  exact ⟨⟨extendsOk,rfl,a,b,c,d,e,rfl,size⟩,.layer (Chain.frame ok e) c d⟩

abbrev repeatStep (_ : Nat) (s t : Current) := Extends s t

structure Installed (v : Text) (n : Nat) (t : Current) : Prop where
  before : Extends (initial v) (next (initial v))
  loop : Rounds n repeatStep 0 n (next (initial v)) t
  levels : t.level = n+1
  slots : t.heap.nodes.length = 22+n*2
  links : Chain v t.heap (n+1) t.top

theorem install_all (v : Text) (bounded : n ≤ 2^53) : ∃ t, Installed v n t := by
  have valid : (initial v).Valid v := ready v
  obtain ⟨one,live⟩ := layer valid
  obtain ⟨t,ran,still⟩ := SmTargetCall.execute (effect:=repeatStep)
    (valid:=fun s => s.Valid v) bounded (fun _ _ _ j => ⟨_,layer j⟩) n (Nat.zero_add n) live
  have count := ran.linear Current.level 1 (fun _ _ _ r => r.count)
  have size := ran.linear (fun s => s.heap.nodes.length) 2 (fun _ _ _ r => r.allocation)
  change t.level = 1 + n * 1 at count
  rw [Nat.mul_one,Nat.add_comm] at count
  refine ⟨t,one,ran,count,size,?_⟩
  rw [← count]
  exact still

end JsProof.Test262.SmSuperDepth
