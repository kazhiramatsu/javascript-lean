import Test262RegExpGroupsFrame

/-! Read a captured binding when evaluating each data property.
The exec closure produces a fresh ordinary result on every call.
It can therefore see different group values on successive calls. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroups
open Objects
open Values (Datum)
open RegExpClosures (write localVar)
open RegExpCallback (Action Context install allocate)
open RegExpResult (literal start Literal built Builder)
open RegExpIterator (functionPrototype)
open RegExpMatchReject (put written)
open StringScripts (World proto getter)
open StringMatchIterator (builtinExec)

inductive Item where
  | datum (d : Datum)
  | reference
  deriving Lean.ToExpr

abbrev Fields := List (Key × Item)

def property (name : String) : Builder Item := fun x v => do
  let val ← match v with
    | .datum d => some (.primitive d)
    | .reference => localVar x.heap name
  return (.fresh val,x)

theorem captured_reference (read : localVar x.heap name = some v) :
    property name x .reference = some (.fresh v,x) := by
  rw [property,read]
  rfl

def exec (name : String) (fields : Fields) : Action := fun h _ _ => do
  let (i,t) ← literal (property name) (start h) fields
  return (.normal (.object i),t.heap)

theorem constructed (ok : exec name fields h self args = some out) :
    ∃ i t, Literal (property name) (start h) fields i t ∧
      h.node i = none ∧ out = (.normal (.object i),t.heap) := by
  rw [exec] at ok
  obtain ⟨⟨i,t⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  have make := built made
  obtain ⟨_,_,free,_⟩ := make
  exact ⟨i,t,built made,free,rfl⟩

def initial (n : Names) := write RegExpProtocol.initial n.group .undef

def vars (n : Names) (h : World) :=
  write (write h n.count (.primitive (.number .posZero))) n.last .undef

def site (rx : RegExpCursor.Context) (pat : RegExpSyntax.Literal) (fn cb : ObjectId)
    (act : Action) : Context :=
  ⟨install (RegExpMatches.ops (some ⟨rx,pat.flags⟩) []) fn act,cb,rx.id⟩

def setup (n : Names) (pat : RegExpSyntax.Literal) (act : Action) :
    Option (Context × World) := do
  let (rx,h) := RegExpCursor.create pat (initial n)
  let (fn,t) := allocate h
  if fn = builtinExec then none
  else
    let u ← put t rx.id RegExpExec.execKey (.object fn)
    let (cb,w) := allocate (vars n u)
    if cb = fn then none else return (site rx pat fn cb act,w)

def Ready (n : Names) (pat : RegExpSyntax.Literal) (act : Action) (c : Context) (w : World) :=
  ∃ rx h fn t u cb, RegExpCursor.create pat (initial n) = (rx,h) ∧
    allocate h = (fn,t) ∧ h.node fn = none ∧ fn ≠ builtinExec ∧
    Objects.Set getter t rx.id RegExpExec.execKey (.object fn) (.object rx.id) 3 (.normal true,u) ∧
    allocate (vars n u) = (cb,w) ∧ (vars n u).node cb = none ∧ cb ≠ fn ∧
    c = site rx pat fn cb act

theorem ready (ok : setup n pat act = some (c,w)) : Ready n pat act c w := by
  rw [setup] at ok
  dsimp only at ok
  split at ok
  next => cases ok
  next fresh =>
    obtain ⟨u,set,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next => cases rest
    next diff =>
      cases rest
      exact ⟨_,_,_,_,u,_,rfl,rfl,Heap.allocate_fresh _ (proto functionPrototype),fresh,
        written set,rfl,Heap.allocate_fresh _ (proto functionPrototype),diff,rfl⟩

end JsProof.Test262.RegExpGroups
