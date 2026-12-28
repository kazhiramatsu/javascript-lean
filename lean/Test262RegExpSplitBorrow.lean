import Test262RegExpSplitRealm

/-! Borrowed split calls accepting only closed primitive operands.
Normal results retain their array origin across custom constructors. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitBorrow
open Objects
open Values (Text Datum)
open StringScripts (World State)
open RegExpMatch (resolve Resolved resolved)
open RegExpSplitRealm (loan)
open RegExpParts (Expected Observed inspect observed)

structure Request where
  arg : Datum
  limit : Datum
  expected : Expected
  deriving Lean.ToExpr

def run (lib : RegExpSplit.Ops State) (h : World) (i : ObjectId) (r : Request) :
    Option World := do
  if resolve h loan then
    let out ← RegExpSplit.run lib h (.object i) (.primitive r.arg) (.primitive r.limit)
    inspect r.expected out
  else none

def Ran (lib : RegExpSplit.Ops State) (h : World) (i : ObjectId) (r : Request) (t : World) :=
  Resolved h loan ∧ ∃ out,
    RegExpSplit.Applied lib h (.object i) (.primitive r.arg) (.primitive r.limit) out ∧
    Observed r.expected out t

theorem ran {lib : RegExpSplit.Ops State} (proto : lib.prototype = 1)
    (ok : run lib h i r = some t) : Ran lib h i r t := by
  rw [run] at ok
  split at ok
  next found =>
    obtain ⟨out,hit,done⟩ := Assign.bind_some_iff.mp ok
    have run := RegExpSplit.run_iff.mp hit
    exact ⟨resolved found,out,run,observed proto run done⟩
  next => cases ok

end JsProof.Test262.RegExpSplitBorrow
