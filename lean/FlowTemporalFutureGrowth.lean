import FlowTemporalFutureRoute

/-!
A two-coordinate allocation account tracks new objects separately
from fresh symbol identities. All old nodes and all slots belonging to
old nodes are preserved. The world can contain arbitrary external data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


structure Growth (w t : World S) (objects symbols : Nat) : Prop where
  extendsHeap : w.extendsHeap t
  size : t.heap.nodes.length = w.heap.nodes.length + objects
  supply : t.symbol = w.symbol + symbols

theorem unchanged (w : World S) : Growth w w 0 0 := ⟨World.unchanged _,rfl,rfl⟩

theorem add (one : Growth w u i j) (two : Growth u t n m) :
    Growth w t (i+n) (j+m) :=
  ⟨World.append one.extendsHeap two.extendsHeap,
    by rw [two.size,one.size,Nat.add_assoc],
    by rw [two.supply,one.supply,Nat.add_assoc]⟩

theorem push (w : World S) (o : Object) (payload : Option Payload) :
    Growth w (w.push o payload) 1 0 := by
  exact ⟨w.push_preserves o payload,
    by simp only [World.push,Heap.allocate,List.length_append,List.length_singleton],rfl⟩

theorem creation {proto : Family → ObjectId} (ok : w.create proto v = some (i,t)) :
    i = w.heap.nodes.length ∧ Growth w t 1 0 := by
  rw [World.create] at ok
  cases good : v.valid <;> rw [good] at ok
  · cases ok
  cases ok
  exact ⟨rfl,push _ _ _⟩

theorem constructed {input : Input} (made : TemporalInvalid.New r w input i t) :
    Growth w t 1 0 := by
  obtain ⟨_,_,_,hit,_⟩ := made
  exact (creation hit).2

theorem setup_growth {input : Option Input} (h : Setup r w input i t) :
    Growth w t (if input.isSome then 1 else 0) 0 := by
  cases h with
  | empty => exact unchanged _
  | bind made => exact constructed made

theorem exception (caught : TemporalInvalid.Caught r w t) : Growth w t 1 0 := by
  obtain ⟨_,raised,_⟩ := caught
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact push _ _ _

end JsProof.Test262.TemporalFutureComposition
