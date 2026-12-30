import Test262UsingEvalRealm

/-!
An early throw in the async callback rejects its own promise immediately. Observe the rejected constructor in the assertion continuation and discharge the original asyncTest result through the same FIFO. A syntax failure cannot consume an await-only disposal turn.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingEval
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open ResourceQueue (promise thenDo subscribe settle run Drained Task)
open ResourceStack (Reads load load_iff)
open UsingOrder (hint)
abbrev Queue := ResourceQueue.State

def start (a : Bool) : Queue :=
  let s : Queue := {world:=realm (hint a)}
  if a then (promise (promise (promise s).2).2).2 else s

def forward (s : Queue) (e : ObjectId) : Option Queue := do
  let t ← settle s 2 (.rejected (.object e))
  let (bridge,u) := promise t
  let (_,v) ← thenDo u 2 (.forward bridge)
  let (checked,w) ← thenDo v bridge (.checkType syntaxCtor)
  let q := ResourceReject.enqueue w (.adopt checked 1)
  let a ← subscribe q 1 (.complete 0)
  subscribe a 0 .observe

def schedule : List Task :=
  [.forward 3 4,.adopt 5 1,.checkType syntaxCtor 5,.forward 1 6,.complete 0,.observe]

def deliver (a : Bool) (s : Queue) (e : ObjectId) : Option Queue := do
  if !a then return s
  let t ← forward s e
  let r ← run 6 t
  guard (r.executed = schedule)
  guard (r.finished = some ResourcePromise.success)
  guard r.jobs.unhandled.isEmpty
  return r

def Delivered (a : Bool) (s : Queue) (e : ObjectId) (r : Queue) : Prop :=
  if a then ∃ t, forward s e = some t ∧ Drained t r ∧
    r.executed = schedule ∧ r.finished = some ResourcePromise.success ∧ r.jobs.unhandled = []
  else r = s

theorem delivered {a s e r} (ok : deliver a s e = some r) : Delivered a s e r := by
  cases a with
  | false => exact (Option.some.inj ok).symm
  | true =>
    obtain ⟨t,helper,rest⟩ := unpack ok
    obtain ⟨u,ran,rest⟩ := unpack rest
    obtain ⟨_,order,rest⟩ := unpack rest
    obtain ⟨_,finished,rest⟩ := unpack rest
    obtain ⟨_,clean,last⟩ := unpack rest
    cases last
    exact ⟨t,helper,ResourceQueue.drained ran,gate.mp order,gate.mp finished,
      List.isEmpty_iff.mp (guarded clean)⟩

def attempt (p : Program) : Option Queue := do
  let s := start p.async
  let k := hint p.async
  guard (load k s.world 2 "SyntaxError" = some (.object syntaxCtor))
  guard (load k s.world 2 "eval" = some (.object evalId))
  let _ ← project p
  let (e,t) := failure s.world
  guard (load k t e "constructor" = some (.object syntaxCtor))
  deliver p.async {s with world:=t} e

def verify (helpers : Bool) (p : Program) :=
  decide (p.async = helpers) && (attempt p).isSome

structure Passed (helpers : Bool) (p : Program) : Prop where
  modes : p.async = helpers
  global : Realm (hint p.async)
  expected : Reads (hint p.async) (start p.async).world 2 "SyntaxError" (.object syntaxCtor)
  builtin : Reads (hint p.async) (start p.async).world 2 "eval" (.object evalId)
  thrown : Early p (start p.async).world
  asserted : let s := start p.async
             let err := failure s.world
             Reads (hint p.async) err.2 err.1 "constructor" (.object syntaxCtor) ∧
               ∃ r, Delivered p.async {s with world:=err.2} err.1 r

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases b : attempt p with
  | none =>
    have false_ := ok.2
    rw [b] at false_
    cases false_
  | some r =>
    obtain ⟨_,expected,rest⟩ := unpack b
    obtain ⟨_,builtin,rest⟩ := unpack rest
    obtain ⟨q,bad,rest⟩ := unpack rest
    obtain ⟨_,found,last⟩ := unpack rest
    exact ⟨ok.1,installed _,load_iff.mp (gate.mp expected),load_iff.mp (gate.mp builtin),
      early bad _,load_iff.mp (gate.mp found),r,delivered last⟩

end JsProof.Test262.UsingEval
