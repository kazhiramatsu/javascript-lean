import FlowLexicalInitAttempt
import FlowLinearIsolate
import Test262LexicalInitScenario

/-!
The optional Annex B copy occurs when a block declaration is evaluated.
It has its own private scope, distinct from the store of lexical cells.
Record both the catch-time cell and any later initialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalInitComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open LexicalInit (Chain Store Site Fault Access Exit)
variable {s t u : Store} {caller strict : Bool} {v : V}
  {k : Site} {chain : Chain} {op : Access} {result : LexicalInit.Exit}

open LexicalInit (Expression Closure plusOne Body)
variable {e : Expression} {f : Closure} {fixed : Bool}
open LexicalInit (initialValue env ErrorKind)
variable {p : LexicalInit.Program} {fault : Fault}
open LexicalInit (Report target visible afterwards)
variable {annex : Bool} {r : Report}


def block : Code JumpBlock.Scope Bool :=
  (modify JumpBlock.Scope.enter).bind fun _ =>
  (update JumpBlock.Scope.evaluate).bind fun _ =>
  .read fun scope => .done scope.legacy.value.isSome

theorem block_eq (home : JumpBlock.Home) (alias : Bool) :
    effect block (JumpBlock.instantiate home alias) =
      some (alias,{home,legacy := if alias then .installed else .absent,
                   lexical := some JumpBlock.innerId,reached := true}) := by
  cases alias <;> rfl

def publish (p : LexicalInit.Program) (strict annex : Bool) : Code Store Bool :=
  if !p.captures then .done false
  else match p.whereAt with
  | .script => .done true
  | .procedure => .done false
  | .block =>
    (isolate (JumpBlock.instantiate .script (JumpBlock.extra strict annex)) block).bind
      fun result => .done result.1

theorem publish_eq (p : LexicalInit.Program) (strict annex : Bool) (s : Store) :
    effect (publish p strict annex) s = some (visible p strict annex,s) := by
  unfold publish visible
  cases p.captures <;> cases p.whereAt <;> try rfl
  cases JumpBlock.extra strict annex <;> rfl

def complete (p : LexicalInit.Program) (i : Site) : Code Store Unit :=
  if p.captures then install i (initialValue p.fixed) else .done ()

theorem complete_eq (p : LexicalInit.Program) (i : Site) (s : Store) :
    store (complete p i) s = (if p.captures then
      LexicalInit.install i (initialValue p.fixed) s else some s) := by
  unfold complete
  cases p.captures
  · rfl
  · exact install_eq ..

def run (p : LexicalInit.Program) (strict annex : Bool) (i : Site) (parent : Chain) :
    Code Store Report :=
  (publish p strict annex).bind fun flag =>
  (expect .reference (attempt p strict i parent)).bind fun err =>
  .read fun caught => (complete p i).bind fun _ => .read fun after =>
    .done ⟨err,caught,after,flag,p.captures && decide (p.whereAt = .script)⟩

theorem run_eq (p : LexicalInit.Program) (strict annex : Bool) (i : Site)
    (parent : Chain) (s : Store) :
    effect (run p strict annex i parent) s =
      (LexicalInit.run p strict annex i parent s).map (fun r => (r,r.finalStore)) := by
  rw [run,sequence,publish_eq,LexicalInit.run,LexicalInit.publication]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,expect_eq,attempt_eq]
  cases LexicalInit.throws .reference (LexicalInit.attempt p strict i parent s) with
  | none => rfl
  | some out =>
    rcases out with ⟨fault,t⟩
    dsimp only [Bind.bind,Option.bind]
    rw [effect,sequence,store_effect,complete_eq]
    cases p.captures <;> cases LexicalInit.install i (initialValue p.fixed) t <;> rfl

theorem run_iff : Trace (run p strict annex k chain) s r t ↔
    LexicalInit.run p strict annex k chain s = some r ∧ r.finalStore = t := by
  rw [Trace,trace_iff,run_eq]
  cases LexicalInit.run p strict annex k chain s with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some out =>
    rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]
    exact and_congr_right fun h => by cases h; rfl

theorem canonical (p : LexicalInit.Program) (strict annex : Bool) (i : Site)
    (parent : Chain) (s : Store) :
    Trace (run p strict annex i parent) s (target p strict annex i s)
      (target p strict annex i s).finalStore :=
  run_iff.mpr ⟨LexicalInit.run_exact ..,rfl⟩

end JsProof.Test262.LexicalInitComposition
