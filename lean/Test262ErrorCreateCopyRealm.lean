import Test262ErrorReceiverBagRead
import ObjectOwnNamesForEach
import ObjectCreate

/-!
The standard shape has just an own message. In a realm with a hidden
stack extension, model either a normal data property or a setter that
stores its argument privately. No getter for the extra property is
postulated to run. Both creation orders are admitted separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorCreateCopy
open Objects Values
open Objects.Properties (Field)
open EnumerateOwnFlag (fresh)
open ErrorReceiverBag (V Memory Events key values attributes number origin handler)

inductive Layout where
  | ordinary
  | data (first : Bool)
  | accessor (first : Bool)
  deriving Repr, Lean.ToExpr

inductive Mode where
  | assign (value : Nat)
  | getter (expected : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  message : Text
  overwrite : Nat
  name : Text
  kind : Mode
  owned : Bool
  deriving Repr, Lean.ToExpr

def Program.k (p : Program) := Key.string p.name

def Layout.attach (l : Layout) (o : Object) : Object :=
  let stack (first : Bool) (d : Descriptor) :=
    let item := (key "stack",d)
    {o with properties := if first then item :: o.properties else o.properties ++ [item]}
  match l with
  | .ordinary => o
  | .data first => stack first (.data (.primitive .undef) true false true)
  | .accessor first => stack first (.accessor (some 22) (some 19) false true)

def root := ({} : Object).put (key "hasOwnProperty") (.data (.object 18) true false true)
def fn : Object := {prototype := some 1}

def start (p : Program) (l : Layout) : Memory :=
  let base := origin p.message
  let h : Memory := ⟨base.heap.nodes ++ [fn,fn,fn,attributes 20,fn],[]⟩
  (h.setNode 0 root).setNode 17 (l.attach (ErrorFamily.errorObject 4 (.given p.message)))

theorem anchor (p : Program) (l : Layout) :
    (start p l).node 17 = some (l.attach (ErrorFamily.errorObject 4 (.given p.message))) ∧
    (start p l).nodes.length = 23 := ⟨rfl,rfl⟩

def setter : Calls Events
  | 19,.object 17,[v],h => (.normal .undef,{h with extra := (v,false)::h.extra})
  | _,_,_,h => (.typeError,h)

def newItem (p : Program) :=
  (values p.overwrite).put Field.configurable.key (.fresh (.primitive (.flag true)))

def update (p : Program) : DenseForEach.Body Memory
  | _,.text s,h => do
    let (i,m) := h.allocate (newItem p)
    let t ← PlainReceiver.wrote setter m 17 (.string s) (.object i) 4
    guard (decide (t.node 23 = h.node 23))
    return t
  | _,_,_ => none

theorem updated {p : Program} {n x h t} (ok : update p n x h = some t) :
    ∃ k i m, x = .text k ∧ h.allocate (newItem p) = (i,m) ∧
      Set setter m 17 (.string k) (.object i) (.object 17) 4 (.normal true,t) ∧
      t.node 23 = h.node 23 := by
  cases x with
  | text s =>
    rw [update] at ok
    obtain ⟨z,write,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨held,ok⟩ := DescriptorScripts.guard_then.mp ok
    cases ok
    exact ⟨s,_,_,rfl,rfl,PlainReceiver.wrote_iff.mp write,of_decide_eq_true held⟩
  | _ => cases ok

def arrays : Arrays.Factory Events := ⟨none,fun _ e => e⟩
def prepare (p : Program) (l : Layout) := OwnNames.run arrays (update p) (start p l) 17

theorem prepared {p : Program} {l h} (ok : prepare p l = some h) :
    OwnNames.Passed arrays (update p) (start p l) 17 h := OwnNames.passed ok

end JsProof.Test262.ErrorCreateCopy
