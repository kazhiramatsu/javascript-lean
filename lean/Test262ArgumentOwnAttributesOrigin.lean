import Test262ArgumentOwnAttributesLex
import Test262ArgumentsRules
import Test262ArgumentsMethods
import Test262FunctionStorage

/-! An ordinary declaration has no formal parameters. Two actuals therefore produce no mapped indices even in sloppy mode. The only object-valued observations are local to a single call and cannot escape into another. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open ArgumentScripts (Frame)

structure Invocation where
  strict : Bool
  left : Nat
  right : Nat
  deriving Lean.ToExpr

def source (q : Invocation) : ArgumentScripts.Program :=
  ⟨[],[.constant (.whole false q.left),.constant (.whole false q.right)],[]⟩

def prepared (v w : V) :=
  let (i,t) := DescriptorScripts.fresh.allocate
    (Arguments.visible DescriptorScripts.root [v,w])
  {t with extra:={t.extra with argumentObjects:=[i]}}

def frame (q : Invocation) (v w : V) : Frame :=
  ArgumentScripts.setup q.strict (source q) [v,w] (prepared v w) 1

def store (m : Frame) : Store := ⟨m.heap.nodes,()⟩

theorem entered (q : Invocation) {v w : V}
    (a : DescriptorScripts.scalarValue (.constant (.whole false q.left)) = some v)
    (b : DescriptorScripts.scalarValue (.constant (.whole false q.right)) = some w) :
    ArgumentScripts.Entered q.strict (source q) (frame q v w) :=
  ⟨[v,w],1,prepared v w,by
    change (DescriptorScripts.scalarValue (.constant (.whole false q.left)) >>= fun x =>
      DescriptorScripts.scalarValue (.constant (.whole false q.right)) >>= fun y =>
      some [x,y]) = some [v,w]
    rw [a,b]
    rfl,rfl,rfl⟩

def argument (q : Invocation) (v w : V) :=
  ArgumentScripts.withMethods q.strict (Arguments.visible DescriptorScripts.root [v,w]) 2 3

theorem roots (q : Invocation) (v w : V) :
    let m := frame q v w
    m.links = [] ∧ m.id = 1 ∧ DescriptorScripts.lookup m.heap "arguments" = some (.object m.id) ∧
    (store m).node m.id = some (argument q v w) ∧
    DescriptorScripts.functionAt m.heap 2 = some .opaqueFunction ∧
    DescriptorScripts.functionAt m.heap 3 = some .opaqueFunction := by
  cases q with
  | mk strict a b => cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem own (q : Invocation) (v w : V) :
    let o := argument q v w
    o.own (key "0") = some (.fresh v) ∧ o.own (key "1") = some (.fresh w) ∧
    o.own (key "length") = some (.data (num 2) true false true) ∧
    o.own (key "caller") = none ∧
    o.own (key "callee") = some (ArgumentScripts.calleeDescriptor q.strict 2) ∧
    o.own (.symbol 0) = some (.data (.object 3) true false true) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem strict_accessor (a b : Nat) (v w : V) :
    (argument ⟨true,a,b⟩ v w).own (key "callee") =
      some (.accessor (some 2) (some 2) false false) :=
  (own ⟨true,a,b⟩ v w).2.2.2.2.1

theorem sloppy_data (a b : Nat) (v w : V) :
    (argument ⟨false,a,b⟩ v w).own (key "callee") = some (.data (.object 2) true false true) :=
  (own ⟨false,a,b⟩ v w).2.2.2.2.1

end JsProof.Test262.ArgumentOwnAttributes
