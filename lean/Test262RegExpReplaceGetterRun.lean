import Test262RegExpReplaceGetterScope

/-! Resolve the symbol call and read the callback binding after the
subject literal. A successful result is saved in a local binding and
read back by the final SameValue assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceGetter
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Edit Receiver Edited edit edited Implements Effect fnObject initial send Sent sent)

def step (p : Program) (c : Scope) : Option World := do
  if localVar c.heap p.names.receiver = some (.object c.receiver.id) ∧
     resolve c.heap (Kind.replace.path c.receiver.id) = true ∧
     localVar c.heap p.names.functionName = some (.object c.fn) then
    let (answer,t) ← send c.receiver (read c.receiver c.getter) c.fn p.subject c.heap true
    let u := write t p.names.dest (text answer)
    if localVar u p.names.dest = some (text p.expected) then some u else none
  else none

structure Completed (p : Program) (c : Scope) (u : World) : Prop where
  receiver : localVar c.heap p.names.receiver = some (.object c.receiver.id)
  method : Resolved c.heap (Kind.replace.path c.receiver.id)
  replacer : localVar c.heap p.names.functionName = some (.object c.fn)
  visited : ∃ t, Sent c.receiver c.getter.edit (read c.receiver c.getter)
    (Access c.receiver c.getter) c.fn p.subject c.heap true p.expected t c.slots ∧
    u = write t p.names.dest (text p.expected)
  observation : localVar u p.names.dest = some (text p.expected)

theorem stepped (ready : Started p c) (ok : step p c = some u) : Completed p c u := by
  obtain ⟨_,_,_,_,_,_,brand,_⟩ := ready
  unfold step at ok
  split at ok
  next yes =>
    obtain ⟨⟨a,t⟩,done,tail⟩ := Assign.bind_some_iff.mp ok
    dsimp only at tail
    split at tail
    next same =>
      cases tail
      have actual := read_back t p.names.dest (text a)
      have eq := actual.symm.trans same
      cases eq
      exact ⟨yes.1,resolved yes.2.1,yes.2.2,⟨t,sent (matched _ _) brand done,rfl⟩,same⟩
    next => cases tail
  next => cases ok

def run (p : Program) : Option World := do step p (← start p)

def check (p : Program) := (run p).isSome

def Verified (p : Program) := ∃ c u, Started p c ∧ Completed p c u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some u =>
    obtain ⟨c,init,hit⟩ := Assign.bind_some_iff.mp hr
    exact ⟨c,u,started init,stepped (started init) hit⟩

end JsProof.Test262.RegExpReplaceGetter
