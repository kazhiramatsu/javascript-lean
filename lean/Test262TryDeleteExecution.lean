import Test262TryDeleteBinding

/-!
The Script has three protected statements. Each contains a sentinel throw after an abrupt statement. The third catch would also handle a Test262Error. Its proof therefore includes the actual ReferenceError entering that catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryDelete
open TryCatch (World V Action accept Accepted accept_iff catchAs enter)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

structure Program where
  first : Text
  want : Text
  second : Text
  deriving Lean.ToExpr

def str (s : Text) := Objects.Value.primitive (.text s)
def failNow : Action := TryFlow.raise (.object 4)

def rejectFallthrough (a : Action) : Action := fun h => do
  let (e,t) ← a h
  match e with
  | .normal _ => failNow t
  | _ => pure (e,t)

theorem unreachable {a : Action} {x s t} (ok : a s = some (.thrown x,t)) :
    rejectFallthrough a s = some (.thrown x,t) :=
  repack ok rfl

def inspect (want : Text) : Action := fun s => do
  let (.normal deleted,t) ← erase "e" s | none
  if deleted then return ← failNow t
  let (.normal (some (.primitive v)),w) ← TryCatch.read false "e" t | none
  if Harness.strict v (.text want) then pure (.normal none,w) else failNow w

theorem denial (v expected : Text) (h : World) :
    let s := enter h [("e",str v)]
    inspect expected s =
      some (if v = expected then .normal none else .thrown (.object 4),s) := by
  let s := enter h [("e",str v)]
  have hit := kept "e" (str v) [] h
  change inspect expected s = _
  unfold inspect
  rw [erase_iff.mpr hit.1]
  dsimp only [bind,Option.bind]
  rw [hit.2]
  by_cases same : v = expected
  · rw [ite_eq_left same]
    have yes : Harness.strict (.text v) (.text expected) = true :=
      decide_eq_true (congrArg JsProof.Values.Datum.text same)
    dsimp only [str]
    rw [yes]
    rfl
  · rw [ite_eq_right same]
    have no : Harness.strict (.text v) (.text expected) = false :=
      decide_eq_false (fun eq => same (JsProof.Values.Datum.text.inj eq))
    dsimp only [str]
    rw [no]
    rfl

def initial := TryCatch.realm [] [] {}
def send (v : Text) : Action := rejectFallthrough (TryFlow.raise (str v))
def missing := rejectFallthrough (TryCatch.read false "e")
def discard (x : String) := catchAs x TryFlow.empty

def run (p : Program) : Option World := do
  let t ← accept (send p.first) (catchAs "e" (inspect p.want)) initial
  let u ← accept (send p.second) (discard "e") t
  accept missing (discard "err") u

theorem first_step (p : Program) (s : World) :
    accept (send p.first) (catchAs "e" (inspect p.want)) s =
      if p.first = p.want then some s else none := by
  unfold accept TryFlow.run
  dsimp only [send,rejectFallthrough,TryFlow.raise,bind,Option.bind,pure,TryFlow.handle,TryFlow.Result.fault]
  unfold catchAs TryCatch.localBlock
  rw [denial]
  by_cases h : p.first = p.want
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

theorem absent :
    TryCatch.read false "e" initial = some (.thrown (.object 5),initial) ∧
      missing initial = some (.thrown (.object 5),initial) :=
  ⟨rfl,unreachable rfl⟩

def Observed (p : Program) :=
  Accepted (send p.first) (catchAs "e" (inspect p.want)) initial initial ∧
  Accepted (send p.second) (discard "e") initial initial ∧
  missing initial = some (.thrown (.object 5),initial) ∧
  Accepted missing (discard "err") initial initial

def check (p : Program) := (run p).isSome

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro hit
    have step := first_step p initial
    by_cases same : p.first = p.want
    · rw [ite_eq_left same] at step
      exact ⟨accept_iff.mp step,accept_iff.mp rfl,absent.2,accept_iff.mp rfl⟩
    · rw [check,run,step,ite_eq_right same] at hit
      cases hit
  · rintro ⟨first,second,_,last⟩
    have flow : run p = some initial :=
      repack (accept_iff.mpr first) (repack (accept_iff.mpr second) (accept_iff.mpr last))
    rw [check,flow];rfl

end JsProof.Test262.TryDelete
