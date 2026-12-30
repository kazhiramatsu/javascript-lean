import Test262RegExpExecOrderApply

/-! Arguments and outcomes are separated. The result object must come
from the matcher. Every expected capture, including undefined, requires
a Get at the proper index after the array brand and length checks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)

inductive Argument where
  | text (v : Text)
  | converted (v : Text)
  deriving Lean.ToExpr

def Argument.prepare (s : Frame) : Argument → Objects.Value × Frame
  | .text v => (.primitive (.text v),s)
  | .converted v =>
    let (i,t) := install s (.result v)
    (.object i,t)

structure Expected where
  cursor : Operand
  index : Signed
  input : Text
  values : List (Option Text)
  deriving Lean.ToExpr

def entry (i k : Nat) (v : Option Text) : Lookup :=
  ⟨i,Assign.indexKey k,.primitive (match v with | none => .undef | some s => .text s)⟩

def entries (i k : Nat) : List (Option Text) → List Lookup
  | [] => []
  | v :: vs => entry i k v :: entries i (k+1) vs

def Expected.reads (e : Expected) (a i : Nat) (v : Objects.Value) : List Lookup :=
  [⟨a,lastKey,v⟩,⟨i,RegExpUnit.indexKey,numeric e.index⟩,
   ⟨i,RegExpUnit.inputKey,.primitive (.text e.input)⟩,
   ⟨i,Assign.lengthKey,natValue e.values.length⟩] ++ entries i 0 e.values

def observe (s : Frame) (a : Active) (arg : Argument) (want : Expected) : Option Frame := do
  let v ← want.cursor.value s
  let input := arg.prepare s
  let (.normal (.object i),h) ← arguments input.2 a input.1 | none
  if (h.node i).isSome && resolve h RegExpItems.brandPath && resolve h (want.reads a.id i v) then
    some {input.2 with heap := h}
  else none

def Observed (s : Frame) (a : Active) (arg : Argument) (want : Expected) (t : Frame) :=
  ∃ v i, want.cursor.value s = some v ∧ t = {(arg.prepare s).2 with heap := t.heap} ∧
    Applied (arg.prepare s).2 a (arg.prepare s).1 (.normal (.object i),t.heap) ∧
    Resolved t.heap RegExpItems.brandPath ∧ RegExpArrayResult.Classified 1 i t.heap ∧
    Resolved t.heap (want.reads a.id i v)

theorem observed (ok : observe s a arg want = some t) : Observed s a arg want t := by
  obtain ⟨v,val,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next i h =>
    split at done
    next saw =>
      cases done
      obtain ⟨first,values⟩ := Bool.and_eq_true_iff.mp saw
      obtain ⟨live,path⟩ := Bool.and_eq_true_iff.mp first
      have origin := applied ran
      cases node : h.node i with
      | none => rw [node] at live;cases live
      | some o =>
        exact ⟨v,i,val,rfl,origin,resolved path,
          RegExpArrayResult.classify origin.origin node,resolved values⟩
    next => cases done
  next => cases done

end JsProof.Test262.RegExpExecOrder
