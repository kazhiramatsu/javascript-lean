import Test262RegExpExecSliceCompile

/-! Evaluate a single literal argument after resolving the local Script
function. Allocate a fresh internal slot record for every call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecSlice
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpSteps (ops)
open RegExpBorrowedText (binding Local local_binding)
open RegExpProtocol (initial)
open RegExpMatch (Lookup)

def prepare (f : Header) (h : World) (r : Literal) : Option (Call × World) := do
  if (binding f).check h &&
      decide (h.node initial.nodes.length = some (f.functionNode (initial.nodes.length+1))) then
    let p ← compile r
    let (c,t) := RegExpCursor.create ⟨p.code,r.flags⟩ h
    return (⟨c,r,p.full⟩,t)
  else none

structure Prepared (f : Header) (h : World) (r : Literal) (x : Call) (t : World) : Prop where
  resolved : (binding f).Read h
  function : h.node initial.nodes.length = some (f.functionNode (initial.nodes.length+1))
  source : x.literal = r
  code : compile r = some ⟨x.context.code,x.full⟩
  created : RegExpCursor.create ⟨x.context.code,r.flags⟩ h = (x.context,t)
  fresh : h.node x.context.id = none
  literal : t.node x.context.id = some StringFlags.literal
  slots : x.context.slots x.context.id = some x.context.code
  parameter : Local f.formal x.self

theorem prepared (ok : prepare f h r = some (x,t)) : Prepared f h r x t := by
  unfold prepare at ok
  split at ok
  next both =>
    obtain ⟨get,ready⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨p,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    obtain ⟨miss,here,_⟩ := RegExpCursor.allocated ⟨p.code,r.flags⟩ h
    exact ⟨Lookup.read get,of_decide_eq_true ready,rfl,read,rfl,miss,here,
      RegExpCursor.Context.branded _,local_binding _ _⟩
  next => cases ok

end JsProof.Test262.RegExpExecSlice
