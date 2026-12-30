import Test262RegExpExecOrderBrand

/-! A saved holder is an identity, never its coerced number. Callback
registration is separate from own properties and from the called marker. -/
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

inductive Body where
  | result (s : Text)
  | signal (before : Option Bool) (error : Signed)
  | numeric (n : Signed)
  | fail
  | unreachable
  deriving Lean.ToExpr

structure Method where
  owner : ObjectId
  fn : ObjectId
  body : Body
  deriving Lean.ToExpr

structure Frame where
  heap : World
  current : Option Active := none
  saved : Option ObjectId := none
  hooks : List Method := []

def first : Frame := {heap := initial}

def Frame.core (x : Frame) : RegExpInstanceStorage.Frame := ⟨x.heap,x.current,x.saved⟩

def literal (x : Frame) (pat : String) : Option Frame := do
  let next ← RegExpInstanceStorage.create x.core (.literal pat)
  return {x with heap := next.heap, current := next.current, saved := next.saved}

theorem allocated (ok : literal f pat = some g) :
    RegExpInstanceStorage.Created f.core (.literal pat) g.core ∧ g.hooks = f.hooks := by
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨RegExpInstanceStorage.created hit,rfl⟩

inductive Operand where
  | number (n : Signed)
  | saved
  deriving Lean.ToExpr

def numeric (n : Signed) : Objects.Value := .primitive (.number n.value)

def Operand.value (s : Frame) : Operand → Option Objects.Value
  | .number n => some (numeric n)
  | .saved => s.saved.map Objects.Value.object

def write (s : Frame) (v : Objects.Value) : Option Frame := do
  let a ← s.current
  let t ← RegExpInstanceStorage.store s.heap a.id v
  return {s with heap := t}

def Wrote (s : Frame) (v : Objects.Value) (t : Frame) :=
  ∃ a, s.current = some a ∧ t = {s with heap := t.heap} ∧
    Set StringScripts.getter s.heap a.id lastKey v (.object a.id) 3 (.normal true,t.heap)

theorem wrote (ok : write s v = some t) : Wrote s v t := by
  obtain ⟨a,cur,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨a,cur,rfl,RegExpInstanceStorage.stored hit⟩

end JsProof.Test262.RegExpExecOrder
