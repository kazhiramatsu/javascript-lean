import Test262ArgumentsRules
import Test262ArgumentsMethods
import Test262EvalResultTransfer
import ObjectFunctionSurface
import Test262PropertyHelper

/-! The only external object the fragment can pass or observe is the
single plain object initialized before the declarations. Every function
invocation allocates fresh objects in a namespace private to that call.
Named outer variables can be written only before they are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

inductive Atom where
  | natural (n : Nat)
  | text (s : Text)
  | shared
  | missing
  deriving Lean.ToExpr

def Atom.value : Atom → V
  | .natural n => num n
  | .text s => .primitive (.text s)
  | .shared => .object 1
  | .missing => .undef

def baseline : DescriptorScripts.Store :=
  let h := DescriptorScripts.fresh
  let (_,u) := h.allocate DescriptorScripts.normalObject
  DescriptorScripts.bindName (DescriptorScripts.reserve u "upper") "obj" (.object 1)

theorem fresh :
    DescriptorScripts.allocate DescriptorScripts.fresh DescriptorScripts.normalObject =
      (.normal (.object 1), (DescriptorScripts.fresh.allocate DescriptorScripts.normalObject).2) ∧
    DescriptorScripts.lookup baseline "obj" = some Atom.shared.value ∧
    baseline.node 1 = some DescriptorScripts.normalObject ∧ baseline.node 2 = none :=
  ⟨rfl,rfl,rfl,rfl⟩

def nat (n : Nat) := Expr.scalar (.constant (.whole false n))
def zero := DescriptorScripts.string [48]
def argZero := Expr.member (.name "arguments") zero
def write (n : Nat) := Statement.act (.write (.name "arguments") zero (nat n))
def parameter (name : String) (n : Nat) := Statement.assign name (nat n)

def project (m : Frame) : Store := ⟨m.heap.nodes,()⟩

def element (m : Frame) (k : Key) := FunctionSurface.read (project m) m.id k

theorem reads {m k v} (ok : element m k = some v) :
    Get FunctionSurface.call (project m) m.id k (.object m.id) 4 (.normal v,project m) :=
  FunctionSurface.read_get ok

def randomKey (m : Frame) (truthy : Bool) :=
  DescriptorScripts.propertyKey m.heap (if truthy then .primitive (.text [48]) else num 0)

theorem both_branches (m : Frame) (truthy : Bool) :
    randomKey m truthy = some (Assign.indexKey 0) := by
  cases truthy <;> rfl'

end JsProof.Test262.ArgumentIsolation
