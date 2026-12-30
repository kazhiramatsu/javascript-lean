import Test262SmStrictArraySequence

/-!
A reusable bridge from closed direct eval programs to strict-shell returns and raisesException. A new exception is observable only after an abrupt completion. Unsupported parser or evaluator operations never satisfy either assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBehavior
open Objects (Heap Outcome)
open GeneratorMeta (V unpack repack)
open SmStrictSyntax (Store Ready next)
open Values (Text)
open EvalResult (Performs)

-- Receiver state and references are internal to one helper predicate.
-- Exceptions use the distinct outer projection used by instanceof.
structure Model (P S : Type) where
  read : Text → Option P
  mode : P → Bool
  execute : P → Option (Outcome S V)

structure State (S : Type) where
  localHeap : Option (Heap S)
  errors : Store

variable {P S : Type}

def result (c : Objects.Completion V) (errors : Store) : EvalResult.Completion :=
  match c with
  | .normal x => .normal x
  | .typeError => .thrown (.object errors.nodes.length)
  | .throwValue x => .thrown x

def after (c : Objects.Completion V) (errors : Store) : Store :=
  match c with
  | .typeError => next errors
  | _ => errors

def Model.engine (m : Model P S) : EvalResult.Engine P (State S) where
  parse s := (m.read s).map fun q => .body (m.mode q) q
  eval direct strict q w := do
    guard (direct && strict == m.mode q)
    let (c,h) ← m.execute q
    pure (result c w.errors,⟨some h,after c w.errors⟩)

def Delivered (m : Model P S) (r : Request) (c : Objects.Completion V) (h : Heap S)
    (errors : Store) :=
  Performs m.engine true ⟨false,true⟩ (.primitive (.text r.code)) ⟨none,errors⟩
    (result c errors) ⟨some h,after c errors⟩ ∧
    Seen r.goal errors (after c errors)

theorem transfers {m : Model P S} {r q c h errors}
    (ok : Ready errors) (read : m.read r.code = some q) (run : m.execute q = some (c,h))
    (passed : r.goal.test c = true) : Delivered m r c h errors := by
  have trace : Performs m.engine true ⟨false,true⟩ (.primitive (.text r.code))
      ⟨none,errors⟩ (EvalResult.transfer (result c errors)) ⟨some h,after c errors⟩ := by
    have source : m.engine.parse r.code = some (.body (m.mode q) q) := by
      change (m.read r.code).map (fun v => EvalResult.Decoded.body (m.mode v) v) = _
      rw [read];rfl
    refine EvalResult.Performs.complete (text:=r.code) (c:=result c errors) rfl rfl source ?_
    refine repack (x:=()) ?_ (repack run ?_)
    · change guard (true && (m.mode q == m.mode q)) = some ()
      cases m.mode q <;> rfl
    · rfl
  have transferred : EvalResult.transfer (result c errors) = result c errors := by cases c <;> rfl
  rw [transferred] at trace
  refine ⟨trace,?_⟩
  generalize r.goal = g at *
  cases g <;> cases c <;> first
    | exact .returned
    | exact .threw (caught ok.caught)
    | cases passed

def Model.probe (m : Model P S) : Probe := fun r => do
  let q ← m.read r.code
  let (c,_) ← m.execute q
  pure (r.goal.test c)

def Model.Checked (m : Model P S) (r : Request) :=
  ∃ q c h, m.read r.code = some q ∧ m.execute q = some (c,h) ∧ r.goal.test c = true ∧
    ∀ s, Ready s → Delivered m r c h s

theorem Model.correct (m : Model P S) (r : Request) :
    m.probe r = some true ↔ m.Checked r := by
  constructor
  · intro ok
    obtain ⟨q,read,ok⟩ := unpack ok
    obtain ⟨⟨c,h⟩,run,ok⟩ := unpack ok
    have passed : r.goal.test c = true := Option.some.inj ok
    exact ⟨q,c,h,read,run,passed,fun _ ready => transfers ready read run passed⟩
  · rintro ⟨q,c,h,read,run,pass,_⟩
    exact repack read (repack run (congrArg some pass))

theorem Model.accepted {m : Model P S} {rs} :
    checkAll m.probe rs = true ↔ Verified m.Checked rs :=
  verified_iff m.correct rs

end JsProof.Test262.SmStrictBehavior
