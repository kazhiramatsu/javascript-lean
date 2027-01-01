import FlowTemporalDeltaResult

/-!
The call sequence has three distinct allocations. The option bag is
created before entering the method, then the other operand is copied
and finally the result Duration is created. No cleanliness assumptions
are needed to recover the original execution relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

def method (strict since hours : Bool) (m : Mode) (r : TemporalInvalid.Realm)
    (a b : Point) (i j : ObjectId) (x : Text) (xs : List Literal) : Code S Unit :=
  seq (dispatch strict since r a b i j) <|
    (allocate ((args hours m x).bag r)).bind fun opt =>
      enter since a b i j [.object j,.object opt] <|
        seq (copy r b) (finish since hours m r a b opt x xs)

theorem call_iff :
    Runs sys (method strict since hours m r a b i j x xs) w () z ↔
    Call strict since hours m r a b i j x xs w z := by
  rw [method,dispatch_step]
  constructor
  · rintro ⟨ctx,resolved,fn,lookup,start⟩
    obtain ⟨opt,t,bag,entered⟩ := Runs.bind_iff.mp start
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp bag
    obtain ⟨fresh,_,blank,_⟩ := World.push_state w ((args hours m x).bag r) none
    obtain ⟨gate,receiver,input,body⟩ := entry_iff.mp entered
    obtain ⟨u,other,last⟩ := seq_iff.mp body
    obtain ⟨seen,d,⟨k,returned,stored⟩,good⟩ := (finish_iff (valid ctx.right)).mp last
    exact ⟨ctx,resolved,fn,lookup,_,_,u,d,k,rfl,rfl,gate,receiver,input,copy_iff.mp other,
      fresh,blank,seen,returned,stored,good⟩
  · intro h
    obtain ⟨opt,t,u,d,k,eq,idx,gate,left,right,op,_,_,seen,made,slot,good⟩ := h.invoke
    exact ⟨h.context,h.resolved,h.callable,h.lookup,Runs.bind_iff.mpr
      ⟨_,_,allocate_iff.mpr ⟨idx.symm,eq.symm⟩,entry_iff.mpr
        ⟨gate,left,right,seq_iff.mpr ⟨_,copy_iff.mpr op,
          (finish_iff (valid h.context.right)).mpr ⟨seen,d,⟨k,made,slot⟩,good⟩⟩⟩⟩⟩

theorem spawned (created : Created r w a i t) :
    i = w.heap.nodes.length ∧ t.heap.nodes.length = w.heap.nodes.length + 1 ∧
    t.symbol = w.symbol := by
  have eq := created.1
  rw [World.create,created.2.1] at eq
  cases eq
  refine ⟨rfl,?_,rfl⟩
  simp only [World.push,Heap.allocate,List.length_append,List.length_singleton]

theorem order (called : Call strict since hours m r a b i j x xs w z) :
    w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + 3 ∧
    z.symbol = w.symbol ∧
    ∃ d, Correct since hours m a b x xs d ∧
      z.heap.node w.heap.nodes.length = some ((args hours m x).bag r) ∧
      z.internal (w.heap.nodes.length + 1) = some b.payload ∧
      z.internal (w.heap.nodes.length + 2) = some (.duration d) := by
  obtain ⟨opt,t,u,d,k,rfl,rfl,_,_,_,⟨o,cp,held⟩,_,_,_,made,read,good⟩ := called.invoke
  obtain ⟨_,bag,_,wt⟩ := World.push_state w ((args hours m x).bag r) none
  have tu := (after_create cp).1
  have uz := (after_create made).1
  have tz := World.append tu uz
  have node := (tz.2 _ _ bag).1
  have shadow := (uz.2 _ _ cp.2.2.2.1).2.trans held.slot
  obtain ⟨oEq,size,first⟩ := spawned cp
  obtain ⟨kEq,len,second⟩ := spawned made
  rw [oEq] at shadow
  rw [kEq,size] at read
  rw [len,size]
  simp only [World.push,Heap.allocate,List.length_append,List.length_singleton] at shadow read ⊢
  exact ⟨World.append wt tz,trivial,second.trans first,d,good,node,shadow,read⟩

end JsProof.Test262.TemporalDeltaComposition
