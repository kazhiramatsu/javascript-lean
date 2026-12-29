import Test262AtomicWaitGateProgram

/-!
A checked list runs in source order for any implementation of the waiter boundary. The history starts with an arbitrary prefix. No accepted call mutates the backing block or enters a waiting queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

def Answer.agrees : Answer → Except Fault Nat → Bool
  | .zero,.ok 0 => true
  | .raised expected,.error actual => decide (actual = expected)
  | _,_ => false

theorem agrees_iff : Answer.agrees a r = true ↔ r = a.value := by
  cases a with
  | zero =>
    cases r with
    | ok n => cases n <;> simp only [Answer.agrees,Answer.value,Except.ok.injEq,
        Nat.succ_ne_zero,Bool.false_eq_true]
    | error => constructor <;> intro no <;> cases no
  | raised expected =>
    cases r with
    | ok => constructor <;> intro no <;> cases no
    | error actual =>
      rw [Answer.agrees,Answer.value,Except.error.injEq,decide_eq_true_eq]

def execute (ctx : Context) (mark : Record S) (resume : Resume S) : List Probe → S → Option S
  | [],s => some s
  | p :: rest,s =>
    let (actual,t) := p.call.eval ctx.layout ctx.defs mark resume s
    if p.expected.agrees actual then execute ctx mark resume rest t else none

def history (ctx : Context) (ps : List Probe) := ps.flatMap (Probe.history ctx)

theorem completed {ps : List Probe} (ok : ∀ p ∈ ps, p.Checked ctx) (mark : Record S)
    (resume : Resume S) (s : S) :
    execute ctx mark resume ps s = some ((history ctx ps).foldl mark s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [execute,(ok p (.head _)).2 _ mark resume s]
    dsimp only
    rw [ite_eq_left (agrees_iff.mpr rfl),history,List.flatMap_cons,folded]
    exact ih (fun q mem => ok q (.tail _ mem)) _

def Program.count (p : Program) := (if p.context.announces then 1 else 0) + p.probes.length

def run (_strict : Bool) (p : Program) : Option Nat :=
  if !p.probes.isEmpty && p.probes.all (Probe.accepts p.context) then some p.count else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  present : p.probes.isEmpty = false
  every : ∀ probe ∈ p.probes, probe.Checked p.context
  count : n = p.count

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next good =>
      obtain ⟨ne,all⟩ := (Bool.and_eq_true _ _).mp good
      exact ⟨by cases ce : p.probes.isEmpty <;> rw [ce] at ne <;> cases ne <;> rfl,fun probe member =>
        accepted_iff.mp ((Values.checked_all _ _).mp all probe member),
        (Option.some.inj ok).symm⟩
    · cases ok
  · intro ok
    have all := (Values.checked_all (Probe.accepts p.context) p.probes).mpr
      fun probe member => accepted_iff.mpr (ok.every probe member)
    rw [all,ok.present,ok.count]
    rfl

theorem Runs.history_exact (ok : Runs strict p last) (resume : Resume (List Event)) (start : List Event) :
    execute p.context remember resume p.probes start = some (start ++ history p.context p.probes) := by
  rw [completed ok.every,remembered]

theorem Runs.independent (ok : Runs strict p last) (mark : Record S) (a b : Resume S) (s : S) :
    execute p.context mark a p.probes s = execute p.context mark b p.probes s := by
  rw [completed ok.every,completed ok.every]

theorem Runs.untouched (ok : Runs strict p last) (resume : Resume S) (h : S) :
    execute p.context (fun s _ => s) resume p.probes h = some h := by
  rw [completed ok.every]
  generalize history p.context p.probes = es
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

end JsProof.Test262.AtomicWaitGate
