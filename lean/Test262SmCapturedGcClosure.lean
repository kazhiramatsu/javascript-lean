import Test262SmCapturedGcLoop

/-!
Recursive calls and forced collections are separate transitions. Each collection may update the inaccessible store, subject to an explicit root-preservation hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCapturedGc
open Objects
open Values (Number)
open GeneratorMeta (V num Store objectProto)
open GeneratorControl (Flow)

inductive FunctionKind where
  | wide | narrow

structure Activation where
  fn : FunctionKind
  argument : Nat
  locals : List V

def frame (fn : FunctionKind) (x : Nat) : Activation :=
  match fn with
  | .wide => ⟨fn,x,List.replicate 7 .undef⟩
  | .narrow => ⟨fn,x,[num x,num x]⟩

-- Both functions shadow the captured name x in a new activation.
-- Unwinding drops the callee's frame, preserving the heap on return.
inductive Recurses (fn : FunctionKind) :
    List Activation → Nat → Memory → V → Memory → Prop where
  | base : Recurses fn stack 0 h (num 0) h
  | call : Recurses fn (frame fn (x+1) :: stack) x h v t →
      Recurses fn stack (x+1) h v t

theorem recurses (fn : FunctionKind) (stack : List Activation) (x) (h) :
    Recurses fn stack x h (num 0) h := by
  induction x generalizing stack with
  | zero => exact .base
  | succ x ih => exact .call (ih _)

theorem Recurses.intact {fn stack x h v t} (r : Recurses fn stack x h v t) :
    v = num 0 ∧ t = h := by
  induction r with
  | base => exact ⟨rfl,rfl⟩
  | call _ ih => exact ih

abbrev Collector := Nat → Memory → Memory

-- The host can discard inaccessible result objects. The only mutable
-- program data still observed through the closure is its captured cell.
def Keeps (gc : Collector) :=
  ∀ i h, h.foo = some h.cell →
    (gc i h).foo = h.foo ∧ (gc i h).cell = h.cell ∧ (gc i h).x = h.x

def retain : Collector := fun _ h => h

theorem retain_keeps : Keeps retain := fun _ _ _ => ⟨rfl,rfl,rfl⟩

def discard : Collector := fun _ h => {h with heap := GeneratorMeta.intrinsicHeap}

theorem discard_keeps : Keeps discard := fun _ _ _ => ⟨rfl,rfl,rfl⟩

def invokeFoo (h : Memory) : Option (Nat × Memory) := do
  guard (h.foo = some h.cell)
  pure (h.x,increment h)

theorem invoke_live {h : Memory} (root : h.foo = some h.cell) :
    invokeFoo h = some (h.x,increment h) := by
  rw [invokeFoo,guard,ite_eq_left root]
  rfl

theorem survives {gc : Collector} (safe : Keeps gc) (i) {h} (live : h.foo = some h.cell) :
    invokeFoo (gc i h) = some (h.x,increment (gc i h)) ∧
    (increment (gc i h)).foo = some (increment (gc i h)).cell ∧
    (increment (gc i h)).cell = h.cell ∧ (increment (gc i h)).x = h.x+1 := by
  obtain ⟨link,cell,value⟩ := safe i h live
  have root : (gc i h).foo = some (gc i h).cell := by rw [link,cell,live]
  refine ⟨?_,root,cell,congrArg Nat.succ value⟩
  rw [invoke_live root,value]

def query (gc : Collector) : Nat → Nat → Memory → Option (List Nat × Memory)
  | 0,_,h => some ([],h)
  | n+1,i,h => do
    let (x,t) ← invokeFoo (gc i h)
    let (xs,u) ← query gc n (i+1) t
    pure (x::xs,u)

def values : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => x :: values n (x+1)

theorem observable {gc : Collector} (safe : Keeps gc) (n i) {h} (live : h.foo = some h.cell) :
    ∃ t, query gc n i h = some (values n h.x,t) ∧ t.foo = some t.cell ∧
      t.cell = h.cell ∧ t.x = h.x+n := by
  induction n generalizing i h with
  | zero => exact ⟨h,rfl,live,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨first,linked,key,value⟩ := survives safe i live
    obtain ⟨t,rest,out,cell,next⟩ := ih (i+1) linked
    rw [value] at next rest
    refine ⟨t,?_,out,cell.trans key,?_⟩
    · rw [query,first]
      change (query gc n (i+1) (increment (gc i h)) >>= _) = _
      rw [rest]; rfl
    · rw [next,Nat.add_right_comm,Nat.add_assoc]

end JsProof.Test262.SmCapturedGc
