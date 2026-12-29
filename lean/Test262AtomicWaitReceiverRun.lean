import Test262AtomicWaitReceiverProgram

/-!
ES2025 provides Float16Array. The extra ordered result also covers the conditional sublist selected in a host without it. A program must contain an unconditional assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitReceiver
open Objects.TypedArrays (Element Fixed Witness Capacity)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)

structure Program where
  context : Context
  probes : List Probe
  deriving Lean.ToExpr, Repr

def Program.active (p : Program) (half : Bool) : List Probe :=
  if half then p.probes else p.probes.filter (fun probe => !probe.conditional)

def Program.count (p : Program) (half : Bool) :=
  (if p.context.announces then 1 else 0) + (p.active half).length

def Program.prepared (p : Program) :=
  p.context.ready && !(p.active false).isEmpty

/-- Every site's TypeError is the expected assertion outcome. The state at
the start already reflects any host transfer and argument evaluation. -/
def visit {S A : Type} (ctx : Context) (request : Probe → Request S)
    (resume : Probe → Location → S → Except Fault A × S) : List Probe → S → Option S
  | [],s => some s
  | p::ps,s => do
    let actual ← p.receiver.resolve ctx p.fresh
    let (.error .typeError,t) := AtomicAccess.invoke p.op actual.target (request p) (resume p) s | none
    visit ctx request resume ps t

theorem rejected_list {S A : Type} {ps : List Probe} (ok : ∀ p ∈ ps, p.Denied ctx)
    (request : Probe → Request S) (resume : Probe → Location → S → Except Fault A × S) (s : S) :
    visit ctx request resume ps s = some s := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨_,_,resolved,_,stopped⟩ := (ok _ (.head _)).early
    rw [visit,resolved]
    dsimp only [Option.bind,Bind.bind]
    rw [stopped]
    exact ih (fun _ mem => ok _ (.tail _ mem))

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.prepared && p.probes.all (Probe.check p.context) then some (p.count true) else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  setup : p.prepared = true
  every : ∀ probe ∈ p.probes, probe.Denied p.context
  count : n = p.count true

theorem run_iff : run strict p = some last ↔ Runs strict p last := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next good =>
      obtain ⟨valid,all⟩ := (Bool.and_eq_true _ _).mp good
      exact ⟨valid,fun probe member =>
        check_iff_denied.mp ((Values.checked_all _ _).mp all probe member),
        (Option.some.inj ok).symm⟩
    · cases ok
  · intro ok
    have all := (Values.checked_all (Probe.check p.context) p.probes).mpr
      fun probe member => check_iff_denied.mpr (ok.every probe member)
    rw [all,ok.setup,ok.count]
    rfl

theorem Runs.ordered {S A : Type} (ok : Runs strict p last) (half : Bool) (request : Probe → Request S)
    (resume : Probe → Location → S → Except Fault A × S) (s : S) :
    visit p.context request resume (p.active half) s = some s := by
  apply rejected_list
  intro probe mem
  cases half
  · exact ok.every probe (List.mem_filter.mp mem).1
  · exact ok.every probe mem

theorem Runs.transfer (ok : Runs strict p last) (consumed : p.context.detached = true) :
    ∃ name a, p.context.setup = .view name a ∧ Transfer a := by
  exact Context.transfer ((Bool.and_eq_true _ _).mp ok.setup).1 consumed

end JsProof.Test262.AtomicWaitReceiver
