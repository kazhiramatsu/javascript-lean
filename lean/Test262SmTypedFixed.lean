import Test262SmTypedFixedRun

/-!
Run each one-off block and its following pair of loop iterations in source order, preserving the assertion heap across all three mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)

def Program.lengths (p : Program) := [p.small,p.large]

def good (p : Program) (m : Mutation) (q : Pair) :=
  pass p.detached m q.once p.empty &&
    decide (drain (p.lengths.map num) = some ()) &&
    p.lengths.all (pass p.detached m q.many)

structure Group (p : Program) (m : Mutation) (q : Pair) (h t : World) : Prop where
  first : Attempt p.detached m q.once p.empty h (effect q.once h)
  rest : Completed num (Attempt p.detached m q.many) p.lengths (effect q.once h) t
  after : Ready t

theorem good_iff {p m q h} (r : Ready h) : good p m q = true ↔ ∃ t, Group p m q h t := by
  rw [good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,SmTypedLoop.drain_iff,
    attempt_iff r,visits_iff (effect_ready q.once r)]
  constructor
  · rintro ⟨⟨once,lit⟩,t,visits,ready⟩
    exact ⟨t,once,SmTypedLoop.completed_iff.mpr ⟨lit,visits⟩,ready⟩
  · rintro ⟨t,g⟩
    obtain ⟨lit,vs⟩ := SmTypedLoop.completed_iff.mp g.rest
    exact ⟨⟨g.first,lit⟩,t,vs,g.after⟩

def approved (p : Program) := good p (.set .sealed) p.sealing &&
  good p (.set .frozen) p.freeze && good p .prevent p.prevent

def Runs (p : Program) := ∃ h i t, Group p (.set .sealed) p.sealing HarnessSelf.initial h ∧
  Group p (.set .frozen) p.freeze h i ∧ Group p .prevent p.prevent i t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,good_iff SmIntrinsicError.initial]
  constructor
  · rintro ⟨⟨⟨h,a⟩,frozen⟩,closed⟩
    obtain ⟨i,b⟩ := (good_iff a.after).mp frozen
    obtain ⟨t,c⟩ := (good_iff b.after).mp closed
    exact ⟨h,i,t,a,b,c⟩
  · rintro ⟨h,i,t,a,b,c⟩
    exact ⟨⟨⟨h,a⟩,(good_iff a.after).mpr ⟨i,b⟩⟩,(good_iff b.after).mpr ⟨t,c⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedFixed
