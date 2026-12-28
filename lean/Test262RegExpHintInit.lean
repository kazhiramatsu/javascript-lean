import Test262RegExpHintHook

/-! An ordinary exec function is allocated after the literal. It
reads the captured input object anew inside the result literal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHint
open Objects
open StringScripts (World proto getter)
open RegExpCallback (allocate Context install)
open RegExpGroups (site exec Fields)
open RegExpMatchReject (put written)
open StringMatchIterator (builtinExec)
open RegExpIterator (functionPrototype)

structure Program where
  name : String
  out : String
  pat : RegExpSyntax.Literal
  fields : Fields
  probe : RegExpResult.Probe
  want : Values.Datum
  deriving Lean.ToExpr

def setup (p : Program) : Option (Context × World) := do
  let (cb,h) ← initHook p.name p.out
  let (rx,t) := RegExpCursor.create p.pat h
  let (fn,u) := allocate t
  if fn = builtinExec ∨ fn = cb then none
  else
    let w ← put u rx.id RegExpExec.execKey (.object fn)
    return (site rx p.pat fn cb (exec p.name p.fields),w)

def Ready (p : Program) (c : Context) (w : World) :=
  ∃ cb h rx t fn u, Initialized p.name p.out cb h ∧
    RegExpCursor.create p.pat h = (rx,t) ∧ allocate t = (fn,u) ∧ t.node fn = none ∧
    ¬(fn = builtinExec ∨ fn = cb) ∧
    Objects.Set getter u rx.id RegExpExec.execKey (.object fn) (.object rx.id) 3 (.normal true,w) ∧
    c = site rx p.pat fn cb (exec p.name p.fields)

theorem ready (ok : setup p = some (c,w)) : Ready p c w := by
  rw [setup] at ok
  obtain ⟨⟨cb,h⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next => cases rest
  next distinct =>
    obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨cb,h,_,_,_,_,initialized init,rfl,rfl,Heap.allocate_fresh _ (proto functionPrototype),
      distinct,written set,rfl⟩

end JsProof.Test262.RegExpHint
