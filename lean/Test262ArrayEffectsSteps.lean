import Test262ArrayEffectsWrites

/-!
A command either runs one action or leaves the heap intact. The
answer expression reads the heap after all actions, including when
the answer is undefined and becomes the next accumulator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
def enabled (f : Frame) (h : Memory) : Option Expr → Option Bool
  | none => some true
  | some e => (e.eval f h).map GeneratorMeta.truth

def step (ordinary : Bool) (f : Frame) (h : Memory) (c : Command) : Option Memory := do
  let yes ← enabled f h c.test
  if yes then c.effect.run ordinary f h else some h

def execute (ordinary : Bool) (f : Frame) (h : Memory) : List Command → Option Memory
  | [] => some h
  | c::rest => do execute ordinary f (← step ordinary f h c) rest

def answer (f : Frame) (h : Memory) : Option Expr → Option V
  | none => some .undef
  | some e => e.eval f h

def invoke (p : Program) (h : Memory) (fn : Invocation) : Option (Outcome State V) := do
  guard (decide (fn.callback = .object mapFn))
  let f : Frame := ⟨p.fn.params,fn⟩
  let t ← execute p.input.ordinaryCall f h p.fn.body
  return (.normal (← answer f t p.fn.answer),t)

inductive Did (ordinary : Bool) (f : Frame) (h : Memory) (c : Command) : Memory → Prop
  | skipped : enabled f h c.test = some false → Did ordinary f h c h
  | acted : enabled f h c.test = some true → Acted ordinary f h c.effect t → Did ordinary f h c t

inductive Effects (ordinary : Bool) (f : Frame) : Memory → List Command → Memory → Prop
  | done : Effects ordinary f h [] h
  | more : Did ordinary f h c u → Effects ordinary f u cs t → Effects ordinary f h (c::cs) t

variable {f : Frame} {h t : Memory} {ordinary : Bool} {c : Command} {cs : List Command}

theorem did (ok : step ordinary f h c = some t) : Did ordinary f h c t := by
  obtain ⟨x,found,ran⟩ := unpack ok
  cases x
  · cases ran; exact .skipped found
  · exact .acted found (acted ran)

theorem effects (ok : execute ordinary f h cs = some t) :
    Effects ordinary f h cs t := by
  induction cs generalizing h with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    obtain ⟨_,first,tail⟩ := unpack ok
    exact .more (did first) (ih tail)

def Called (p : Program) (h : Memory) (fn : Invocation) (out : Outcome State V) :=
  let f : Frame := ⟨p.fn.params,fn⟩
  fn.callback = .object mapFn ∧ Effects p.input.ordinaryCall f h p.fn.body out.2 ∧
    ∃ v, answer f out.2 p.fn.answer = some v ∧ out.1 = .normal v

theorem invoked {p fn out} (ok : invoke p h fn = some out) : Called p h fn out := by
  obtain ⟨_,cb,rest⟩ := unpack ok
  obtain ⟨_,done,rest⟩ := unpack rest
  obtain ⟨_,v,eq⟩ := unpack rest
  cases eq
  exact ⟨of_decide_eq_true (guarded cb),effects done,_,v,rfl⟩
end JsProof.Test262.ArrayEffects
