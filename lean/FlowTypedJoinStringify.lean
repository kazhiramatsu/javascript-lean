import FlowClassSearchMethods
import ObjectArrayJoinDispatch

/-! Array.prototype.toString boxes its receiver, looks up join and
calls either that method or the intrinsic fallback. The callable test
runs in the heap left by the lookup. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.JoinDispatch
open Objects (Heap)
open ObjectEffect (Code next chain)
open Effect (Implements)
open Objects.ArrayJoin (Dispatch joinKey)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  base : IndexSearch.Methods S Q R
  call : Objects.Value → Objects.Value → List Objects.Value → Code S Q R Objects.Value

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Dispatch S) : Prop where
  base : IndexSearch.Models sys m.base ops.base
  call : ∀ fn self args, Implements sys (m.call fn self args) (fun h => ops.call h fn self args)

variable {m : Methods S Q R} {ops : Dispatch S}

def invoke (m : Methods S Q R) (ops : Dispatch S) (i : Nat) (v : Objects.Value) :
    Code S Q R Objects.Value :=
  .read fun h => m.call (ops.select h v) (.object i) []

theorem invoke_iff (ok : Models sys m ops) (i v) :
    Implements sys (invoke m ops i v) (fun h => ops.call h (ops.select h v) (.object i) []) := by
  intro h out t
  rw [invoke,Runs.read_iff]
  exact ok.call _ _ _

def read (m : Methods S Q R) (ops : Dispatch S) (i : Nat) : Code S Q R Objects.Value :=
  next (m.base.get i joinKey) (invoke m ops i)

theorem read_iff (ok : Models sys m ops) (i : Nat) :
    Implements sys (read m ops i) (fun h => Objects.Compound.chain
      (ops.base.get h i joinKey) (fun v t => ops.call t (ops.select t v) (.object i) [])) :=
  chain (ok.base.get i joinKey) (invoke_iff ok i)

def stringify (m : Methods S Q R) (ops : Dispatch S) (v : Objects.Value) :=
  next (IndexSearch.boxed m.base v) (read m ops)

theorem stringify_iff (ok : Models sys m ops) (v : Objects.Value) :
    Implements sys (stringify m ops v) (fun h => Objects.ArrayJoin.stringify ops h v) :=
  chain (IndexSearch.boxed_iff ok.base v) (read_iff ok)

theorem trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops)
    {v h out t} :
    VM.Trace e (VM.start (stringify m ops v) h) (VM.start (.done out) t) ↔
      Objects.ArrayJoin.Stringifies ops h v (out,t) :=
  (Implements.trace (stringify_iff ok v)).trans Objects.ArrayJoin.stringify_iff

end JsProof.Flow.JoinDispatch
