import Test262RegExpGlobalPrintCall

/-! First reset lastIndex and inspect the replacement text. In the
second phase reset a captured counter and inspect it after the same
replacement algorithm. Each public flag write runs ordinary Set. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobalPrint
open Objects
open Values (Datum Text)
open StringScripts (World getter)
open RegExpMatch (resolve Resolved resolved)
open RegExpMatchReject (put written)
open RegExpGlobal (Receiver Operand Library reset reset_count store Stored stored)
open RegExpClosures (localVar)

structure Probe where
  operand : Operand
  subject : Text
  replacement : Text
  expected : Datum
  deriving Lean.ToExpr

inductive Phase where
  | original
  | custom (fn : ObjectId) (body : RegExpGlobal.Function)

def Phase.library (r : Receiver) : Phase → Library
  | .original => RegExpMatches.ops (some ⟨⟨r.id,r.source.code⟩,r.source.flags⟩) []
  | .custom fn f => RegExpGlobal.ops fn f r

def clear (r : Receiver) (h : World) : Phase → Option World
  | .original => put h r.id RegExpExec.lastKey RegExpQuery.zero
  | .custom _ f => some (reset f h)

inductive Cleared (r : Receiver) (h : World) : Phase → World → Prop where
  | position : Objects.Set getter h r.id RegExpExec.lastKey RegExpQuery.zero (.object r.id) 3
      (.normal true,t) → Cleared r h .original t
  | count : localVar (reset f h) f.counter = some RegExpQuery.zero →
      Cleared r h (.custom fn f) (reset f h)

theorem cleared (ok : clear r h phase = some t) : Cleared r h phase t := by
  cases phase with
  | original => exact .position (written ok)
  | custom => cases ok;exact .count (reset_count ..)

def observe (h : World) (v : Objects.Value) : Phase → Option Objects.Value
  | .original => some v
  | .custom _ f => localVar h f.counter

def path (r : Receiver) := RegExpProtocol.Kind.replace.path r.id

def step (r : Receiver) (phase : Phase) (h : World) (p : Probe) : Option World := do
  let t ← clear r h phase
  let u ← store t r .global p.operand
  if resolve u (path r) then
    let (value,w) ← invoke (phase.library r) r.id u p.subject p.replacement
    let .primitive d ← observe w value phase | none
    if Harness.same d p.expected then return w else none
  else none

def Step (r : Receiver) (phase : Phase) (h : World) (p : Probe) (w : World) :=
  ∃ t u value d, Cleared r h phase t ∧ Stored t r .global p.operand u ∧
    Resolved u (path r) ∧ Invoked (phase.library r) r.id u p.subject p.replacement value w ∧
    observe w value phase = some (.primitive d) ∧ Harness.same d p.expected = true

theorem stepped (ok : step r phase h p = some w) : Step r phase h p w := by
  obtain ⟨t,clear,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,write,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next path =>
    obtain ⟨⟨value,z⟩,run,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨v,seen,done⟩ := Assign.bind_some_iff.mp rest
    cases v with
    | object | symbol => cases done
    | primitive d =>
      dsimp only at done
      split at done
      next good =>
        cases done
        exact ⟨t,u,value,d,cleared clear,stored write,resolved path,invoked run,seen,good⟩
      next => cases done
  next => cases rest

def run (r : Receiver) (phase : Phase) : World → List Probe → Option World
  | h,[] => some h
  | h,p :: rest => (step r phase h p).bind fun t => run r phase t rest

inductive Trace (r : Receiver) (phase : Phase) : World → List Probe → World → Prop where
  | nil : Trace r phase h [] h
  | cons : Step r phase h p t → Trace r phase t rest w → Trace r phase h (p :: rest) w

theorem trace (ok : run r phase h probes = some w) : Trace r phase h probes w := by
  induction probes generalizing h with
  | nil => cases ok;exact .nil
  | cons p rest ih =>
    rw [run] at ok
    obtain ⟨t,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

end JsProof.Test262.RegExpGlobalPrint
