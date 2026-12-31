import Test262FunctionLiteralClosureConvert

/-! Each execution allocates three independent literal objects including the function's ordinary prototype plus a distinct callable. The local variable proto does not supply the internal prototype of obj. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

abbrev Fields := List (String × Nat)

def entries (fs : Fields) := fs.map fun (k,n) => data k (num n)

structure Layout where
  localValue : Nat
  slots : Fields
  result : Nat
  first : Text
  second : Text
  deriving Lean.ToExpr

structure Allocation where
  localProto : ObjectId
  table : ObjectId
  method : ObjectId
  heap : Store

def install (h : Store) (p : Layout) : Allocation :=
  let (other,t) := newObject h [data "p8" (num p.localValue)]
  let (obj,u) := newObject t (entries p.slots)
  let (i,v) := FunctionNew.ordinary u "m" 0
  let fields := entries p.slots ++ [data "m" (.object i)]
  ⟨other,obj,i,v.setNode obj {prototype := some 0,properties := fields}⟩

def leftAllocation (p : Layout) := install origin p
def rightAllocation (p : Layout) := install (leftAllocation p).heap p

theorem separate (p : Layout) :
    let a := leftAllocation p
    let b := rightAllocation p
    a.table ≠ b.table ∧ a.method ≠ b.method ∧ a.localProto ≠ a.table ∧
    b.localProto ≠ b.table ∧ a.localProto ≠ 0 ∧ b.localProto ≠ 0 := by
  change 5 ≠ (9:Nat) ∧ 7 ≠ (11:Nat) ∧ 4 ≠ (5:Nat) ∧
    8 ≠ (9:Nat) ∧ 4 ≠ (0:Nat) ∧ 8 ≠ (0:Nat)
  decide

def Literal (h : Store) (a : Allocation) (p : Layout) :=
  h.node a.table = some {prototype := some 0,properties := entries p.slots ++ [data "m" (.object a.method)]} ∧
  h.node a.method = some (FunctionNew.ordinaryFunction "m" 0 (a.method - 1))

theorem both (p : Layout) :
    Literal (rightAllocation p).heap (leftAllocation p) p ∧ Literal (rightAllocation p).heap (rightAllocation p) p :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end JsProof.Test262.FunctionLiteralClosure
