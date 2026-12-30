import Test262RegExpLiveCursorRow

/-! Populate an ordinary source array, obtain its iterator, and pass
the actual yielded flags to each iteration. Continue from the exact
heap of the exhausted iterator, overwriting the receiver variable
with a newly constructed RegExp before each following use. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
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
open Iteration
open RegExpDot (layout)
open RegExpExecFallback (Atom empty fill Filled filled Relation Iterated iterated)

def beginLoop (xs : List Atom) (h : World) : Option (List Objects.Value × Indexed.World State) := do
  let (i,u) := h.allocate empty
  let (values,t) ← fill i xs 0 u
  if (RegExpLiveCursor.values i).check t then
    let (j,w) := t.allocate (proto owner)
    if (nextMethod j).check w then return (values,Indexed.start w i .value)
  none

def Began (xs : List Atom) (h : World) (vs : List Objects.Value) (w : Indexed.World State) :=
  ∃ i u t j z, h.allocate empty = (i,u) ∧ h.node i = none ∧ Filled i xs 0 u vs t ∧
    (RegExpLiveCursor.values i).Read t ∧ t.allocate (proto owner) = (j,z) ∧ t.node j = none ∧
    (nextMethod j).Read z ∧ w = Indexed.start z i .value

theorem began (ok : beginLoop xs h = some (vs,w)) : Began xs h vs w := by
  obtain ⟨⟨vals,t⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next left =>
    split at rest
    next right =>
      cases rest
      exact ⟨_,_,_,_,_,rfl,h.allocate_fresh empty,filled built,Lookup.read left,rfl,
        t.allocate_fresh (proto owner),Lookup.read right,rfl⟩
    next => cases rest
  next => cases rest

def loop (xs : List Atom) (body : ArrayBody.Action State) (h : World) : Option World := do
  let (vs,w) ← beginLoop xs h
  let t ← ArrayBody.drain layout body vs w
  return t.heap

def Looped (xs : List Atom) (P : Relation) (h t : World) :=
  ∃ vs w z, Began xs h vs w ∧ vs.length = xs.length ∧ Iterated P vs w z ∧
    z.cursor.source = none ∧ t = z.heap

theorem looped {body : ArrayBody.Action State} {P : Relation}
    (link : ∀ {x h t}, body x h = some t → P x h t) (ok : loop xs body h = some t) :
    Looped xs P h t := by
  obtain ⟨⟨vs,w⟩,start,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,walk,done⟩ := Assign.bind_some_iff.mp more
  cases done
  have ready := began start
  obtain ⟨_,_,_,_,_,_,_,made,_⟩ := ready
  have steps := ArrayBody.drained walk
  exact ⟨vs,w,z,began start,made.length,iterated link steps,steps.exhausted,rfl⟩

structure Program where
  names : Names
  inputs : List Text
  repeated : Row
  remaining : List (Text × Row)
  deriving Lean.ToExpr

def Program.atoms (p : Program) : List Atom := p.inputs.map fun s => .primitive (.text s)

def sequenceOf (n : Names) : List (Text × Row) → World → Option World
  | [],h => some h
  | (f,r) :: xs,h => do sequenceOf n xs (← row n r f h)

inductive Trace (n : Names) : List (Text × Row) → World → World → Prop
  | nil : Trace n [] h h
  | cons : Evaluated n r f h t → Trace n xs t u → Trace n ((f,r)::xs) h u

theorem traced (ok : sequenceOf n xs h = some t) : Trace n xs h t := by
  induction xs generalizing h with
  | nil => cases ok; exact .nil
  | cons pair xs ih =>
    obtain ⟨f,r⟩ := pair
    rw [sequenceOf] at ok
    obtain ⟨_,step,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (evaluated step) (ih tail)

def run (p : Program) : Option World := do
  let h ← declare p.names
  let t ← loop p.atoms (iteration p.names p.repeated) h
  sequenceOf p.names p.remaining t

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ h t u, Declared p.names h ∧ Looped p.atoms (IterationStep p.names p.repeated) h t ∧
    Trace p.names p.remaining t u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some t =>
    unfold run at hr
    obtain ⟨h,set,rest⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨u,ran,tail⟩ := Assign.bind_some_iff.mp rest
    exact ⟨h,u,t,declared set,looped iterationStep ran,traced tail⟩

end JsProof.Test262.RegExpLiveCursor
