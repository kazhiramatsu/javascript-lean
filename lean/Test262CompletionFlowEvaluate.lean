import Test262CompletionFlowSwitch

/-!
The evaluator uses an explicit nesting depth and loop round budget.
The source adapter declines exhausted computations. State survives every
completion, including a normal or abrupt finally and a labeled exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

/-- Statement rules parameterized by their interpretation of nested
statements. Each operation threads the heap projection, including on
an abrupt path. Only empty ordinary objects enter a with environment
and no admitted identifier can resolve on their prototype chain. -/
def level (rounds : Nat) (inner : Statement → Action) : Statement → Action
  | .blank => fun s => some (empty,s)
  | .value v => fun s => some (returned v,s)
  | .jump k => fun s => some (⟨k,none⟩,s)
  | .raise v => fun s => some (⟨.thrown,some v⟩,s)
  | .block items => sequence inner items
  | .choose cond yes no => selected cond (inner yes) (inner no)
  | .label name body => fun s => do
    let (c,t) ← inner body s
    return (c.label name,t)
  | .once labels body => doOnce labels (inner body)
  | .loop setup test advance body => fun s => do
    let entered ← setup.run s
    let p : Loop := ⟨test,inner body,advance,[]⟩
    p.run rounds .undef entered
  | .each name feed body =>
    (Entries.mk name feed.closable (inner body)).run feed.enumerate .undef
  | .switchOn v cs => dispatch inner v cs
  | .attempt body handler final =>
    finalize (handle (inner body) (handler.map inner)) (final.map inner)
  | .withEmpty body => protect (inner body)

def evaluate (rounds : Nat) : Nat → Statement → Action
  | 0 => fun _ _ => none
  | depth+1 => level rounds (evaluate rounds depth)

def Script.run (p : Script) (depth rounds : Nat) : Action := fun s => do
  let declared ← prepare s p.names
  let start ← p.setup.run declared
  evaluate rounds depth p.body start

theorem script_iff {p : Script} {depth rounds s r t} :
    p.run depth rounds s = some (r,t) ↔
      ∃ ready start, prepare s p.names = some ready ∧ p.setup.run ready = some start ∧
        evaluate rounds depth p.body start = some (r,t) := by
  rw [Script.run]
  constructor
  · intro ok
    obtain ⟨ready,decl,ok⟩ := unpack ok
    obtain ⟨start,init,ok⟩ := unpack ok
    exact ⟨ready,start,decl,init,ok⟩
  · rintro ⟨_,_,decl,init,run⟩
    exact repack decl (repack init run)

theorem loop_iff {inner : Statement → Action} {setup : Mutation} {test advance body}
    {rounds s r t} :
    level rounds inner (.loop setup test advance body) s = some (r,t) ↔
      ∃ start need, setup.run s = some start ∧
        Iterations ⟨test,inner body,advance,[]⟩ .undef start need r t ∧ need ≤ rounds := by
  rw [level]
  constructor
  · intro ok
    obtain ⟨start,init,ok⟩ := unpack ok
    obtain ⟨need,run,le⟩ := run_iff.mp ok
    exact ⟨start,need,init,run,le⟩
  · rintro ⟨_,_,init,run,le⟩
    exact repack init (run_iff.mpr ⟨_,run,le⟩)

theorem finalize_iff {body final : Action} {s c t} :
    finalize body (some final) s = some (c,t) ↔
    ∃ prior u later, body s = some (prior,u) ∧ final (u.emit .finallyBlock) = some (later,t) ∧
      c = cleanup prior later := by
  rw [finalize]
  constructor
  · intro ok
    obtain ⟨⟨prior,u⟩,h,ok⟩ := unpack ok
    obtain ⟨⟨later,v⟩,j,ok⟩ := unpack ok
    cases ok
    exact ⟨prior,u,later,h,j,rfl⟩
  · rintro ⟨_,_,_,h,j,rfl⟩
    exact cleanup_result h j

/-- A normal finally cannot replace a previous value. Its writes
remain, and an abrupt finally takes priority, even when empty. -/
theorem final_priority {body final : Action} {s u v r c}
    (done : body s = some (c,u)) (post : final (u.emit .finallyBlock) = some (r,v)) :
    finalize body (some final) s =
      some (if r.kind = .normal then c.withUndefined else r.withUndefined,v) :=
  cleanup_result done post

end JsProof.Test262.Completions.Flow
