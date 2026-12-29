import Test262IteratorZipResultCalls

/-!
The helper is consumed using its actual @@iterator and next methods
on the same continuation frame. In particular, no value is read
from the traversal result once done becomes true.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipResult
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod arrayConstructor)

def factories : List Input → Memory → Option (List V × Memory)
  | [],h => some ([],h)
  | x::xs,h => do
    let (i,t) ← factory h x
    let (vs,u) ← factories xs t
    return (.object i::vs,u)

structure Ready where
  context : Context
  iterator : Record
  heap : Frame

def prepare (p : Program) (mode : Text) : Option Ready := do
  let m := IteratorZip.method p.keyed
  guard (Indexed.read initial ctor (key m.key) = some (.object m.id))
  let (vs,h) ← factories p.sources initial
  let obj ← IteratorZip.objectOf p.keyed (p.sources.map fun s => key s.label) vs
  let (src,h) := h.allocate obj
  let (opts,h) := h.allocate (root.put Zip.modeKey (.fresh (.primitive (.text mode))))
  let (.normal cfg,t) ← Zip.configure hooks h (.object src) (.object opts) | none
  let (fmt,xs,u) ← if p.keyed then do
    let (.normal (ks,xs),u) ← Zip.keyedLanes hooks (Zip.ordinary hooks) symbol cfg t | none
    some (Zip.Format.keyed ks,xs,u)
  else do
    let (.normal xs,u) ← Zip.arrayLanes hooks symbol 16 cfg t | none
    some (Zip.Format.array arrayProto,xs,u)
  let (id,u) := u.allocate {prototype := some helperProto}
  let c : Context := ⟨⟨hooks,0,cfg.mode,fmt⟩,id,iteratorMethod,requestFn .next,
    requestFn .leave,symbol,arrayConstructor,arrayProto⟩
  let x := Zip.Consumer.expand (log u p.enter) xs
  let (.normal r,y) ← Zip.iterable (Zip.Consumer.hooks c) symbol id x | none
  return ⟨c,r,y⟩

def append (h : Frame) (msg : Text) : Frame :=
  let old := h.extra.cell
  let updated := {old with data := {old.data with log := msg::old.data.log}}
  {h with extra := {h.extra with cell := updated}}

def traverse (r : Ready) (msg : Text) : Nat → Frame → Option Frame
  | 0,_ => none
  | fuel+1,h => do
    let (move,t) ← step (Zip.Consumer.hooks r.context) true r.iterator h
    match move with
    | .exhausted => some t
    | .failed .. => none
    | .item _ => traverse r msg fuel (append t msg)

inductive Traversed (r : Ready) (msg : Text) : Frame → Frame → Prop where
  | done (ran : Moved (Zip.Consumer.hooks r.context) true r.iterator h (.exhausted,t)) :
      Traversed r msg h t
  | more (ran : Moved (Zip.Consumer.hooks r.context) true r.iterator h (.item v,t))
      (tail : Traversed r msg (append t msg) u) : Traversed r msg h u

theorem traversed {r msg fuel h t} (ok : traverse r msg fuel h = some t) :
    Traversed r msg h t := by
  induction fuel generalizing h with
  | zero => cases ok
  | succ f ih =>
    obtain ⟨⟨m,s⟩,ran,eq⟩ := unpack ok
    cases m with
    | exhausted => cases eq; exact .done (step_iff.mp ran)
    | failed => cases eq
    | item v => exact .more (step_iff.mp ran) (ih eq)

def expected (p : Program) (mode : Text) : List Text :=
  p.expected ++ if mode = ascii "shortest" then p.short else p.full

def check (p : Program) (mode : Text) : Bool :=
  match prepare p mode with
  | none => false
  | some r =>
    match traverse r p.loop 24 r.heap with
    | none => false
    | some out => decide (out.extra.invalid = false) &&
      decide (out.extra.cell.data.invalid = false) &&
      decide (out.extra.cell.data.log.reverse = expected p mode)

def Produced (p : Program) (mode : Text) : Prop :=
  ∃ r out, prepare p mode = some r ∧ Traversed r p.loop r.heap out ∧
    out.extra.invalid = false ∧ out.extra.cell.data.invalid = false ∧
    out.extra.cell.data.log.reverse = expected p mode

theorem checked {p mode} (ok : check p mode = true) : Produced p mode := by
  rw [check] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rw [Bool.and_eq_true,Bool.and_eq_true] at ok
      exact ⟨_,_,by assumption,traversed (by assumption),of_decide_eq_true ok.1.1,
        of_decide_eq_true ok.1.2,of_decide_eq_true ok.2⟩

end JsProof.Test262.IteratorZipResult
