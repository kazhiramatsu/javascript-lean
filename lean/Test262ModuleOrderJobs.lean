import Test262ModuleOrderPropagate

/-!
The host opens available sources eagerly. One queue carries the start
signals, the suspended execution and both dynamic imports. A successful
finally callback returns the length from push. Its return is resolved
before restoring the previous result and the subsequent catch absorbs
only rejections. The observer is the last reaction of Promise.all.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Async (Outcome)

def eachStart (w : World) (i : Nat) : Option World := do
  guard (i < 2 && !w.starts.contains i)
  let t := {w with starts := i :: w.starts}
  if w.starts.isEmpty then return t
  settle t .starts (.fulfilled startedArray)

def eachImport (w : World) (s : Side) : Option World := do
  guard (!w.imports.contains s)
  let t := {w with imports := s :: w.imports}
  if w.imports.isEmpty then return t
  settle t .imports (.fulfilled importsArray)

def resume : Outcome → Outcome
  | .fulfilled _ => unitResult
  | .rejected e => .rejected e

def outcome : Outcome → Completion
  | .fulfilled _ => .normal
  | .rejected e => .abrupt e

theorem resumed (r : Outcome) : (outcome r).result = resume r := by cases r <;> rfl

def published (s : Side) : Outcome → Outcome
  | .fulfilled _ => .fulfilled (.object s.namespaceId)
  | .rejected e => .rejected e

def recovered : Outcome → Outcome
  | .fulfilled x => .fulfilled x
  | .rejected _ => unitResult

def cleanup (p : Program) (w : World) (s : Side) (r : Outcome) : Option World := do
  let seq := w.log ++ [(s.branch p).label]
  let t ← alloc {w with log := seq} (.value s)
  let t ← settle t (.value s) (.fulfilled (.scalar (.number (.ofNat seq.length))))
  let t ← thenDo t (.value s) (.thunk s) (.restore s r)
  return adopt t (.thunk s) (.finalized s)

def report (p : Program) (w : World) : Option World := do
  let same := decide (w.log = p.expected)
  let t := {w with checks := same :: w.checks}
  if same then settle {t with reports := t.reports + 1} .report unitResult
  else settle t .report (.rejected (.testError 0))

def react (ed : Edition) (p : Setup) (w : World) : Job → Option World
  | (.startParent,.fulfilled _) => do
    let t ← enter p w .parent
    return adopt t (.finalized .parent) .outer
  | (.eachStart i,.fulfilled _) => eachStart w i
  | (.release,.fulfilled v) => do
    let r := if p.code.rejects then Outcome.rejected v else Outcome.fulfilled v
    let t ← settle w (.cell p.blocker) r
    settle t .release unitResult
  | (.resume,r) => settle w .execution (resume r)
  | (.propagate,r) => propagate ed w (outcome r)
  | (.publish s,r) => settle w (.dynamic s) (published s r)
  | (.cleanup s,r) => cleanup p.code w s r
  | (.restore s previous,.fulfilled _) => settle w (.thunk s) previous
  | (.adopt source dest,.fulfilled _) => listen w source (.forward dest)
  | (.forward dest,r) => settle w dest r
  | (.recover s,r) => settle w (.caught s) (recovered r)
  | (.eachImport s,.fulfilled _) => eachImport w s
  | (.report,.fulfilled _) => report p.code w
  | _ => none

def pop (w : World) (job : Job) (rest : List Job) :=
  {w with engine := {w.engine with queue := rest},trace := job :: w.trace}

def drive (ed : Edition) (p : Setup) : Nat → World → Option World
  | 0,_ => none
  | n+1,s =>
    match s.engine.queue with
    | [] => some s
    | j :: tail => react ed p (pop s j tail) j >>= drive ed p n

inductive Drives (ed : Edition) (p : Setup) : World → World → Prop where
  | stop : s.engine.queue = [] → Drives ed p s s
  | step : s.engine.queue = j :: tail → react ed p (pop s j tail) j = some t →
      Drives ed p t last → Drives ed p s last

open Objects

theorem driven {ed p fuel s last} (ok : drive ed p fuel s = some last) :
    Drives ed p s last := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    cases q : s.engine.queue with
    | nil => rw [q] at ok; cases ok; exact .stop q
    | cons j tail =>
      rw [q] at ok
      obtain ⟨mid,h,next⟩ := Assign.bind_some_iff.mp ok
      exact .step q h (ih next)

theorem Drives.unique {ed p s a b} (x : Drives ed p s a) (y : Drives ed p s b) : a = b := by
  induction x generalizing b with
  | stop hx =>
    cases y with
    | stop => rfl
    | step hy => cases hx.symm.trans hy
  | step hx h _ ih =>
    cases y with
    | stop hy => cases hy.symm.trans hx
    | step hy h' rest =>
      cases hx.symm.trans hy
      cases Option.some.inj (h.symm.trans h')
      exact ih rest

end JsProof.Test262.ModuleOrder
