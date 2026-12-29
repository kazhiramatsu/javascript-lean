import Test262AtomicCellView

/-!
A single trace per element type suffices for all checked factories and for both byte orders. Replaying that trace against a concrete block gives a transition at each byte address in source order, the final result and a frame property for every disjoint region. The inverse direction recovers the same log from the concrete reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

open TypedArrayFamily (Factory)

structure Program where
  source : Source
  code : List Call
  deriving Lean.ToExpr, Repr

def Claim.asserted : Claim → Bool
  | .discard => false
  | _ => true

def Program.probes (p : Program) :=
  p.source.factories.length * p.source.lanes.length * (p.code.filter (fun c => c.check.asserted)).length

def Program.verify (p : Program) (e : Element) : Bool :=
  lane e && (execute (format e) p.code 0).isSome

def run (_strict : Bool) (p : Program) : Option Nat :=
  if decide (0 < p.probes) && p.source.lanes.all p.verify then some p.probes else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  positive : 0 < p.probes
  each : ∀ e ∈ p.source.lanes, lane e = true ∧ ∃ log, Executes (format e) p.code 0 log
  probes : n = p.probes

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next both =>
      obtain ⟨positive,all⟩ := (Bool.and_eq_true _ _).mp both
      refine ⟨of_decide_eq_true positive,?_,(Option.some.inj ok).symm⟩
      intro e mem
      obtain ⟨lane,exec⟩ := (Bool.and_eq_true _ _).mp
        ((Values.checked_all _ _).mp all e mem)
      cases ran : execute (format e) p.code 0 with
      | some log => exact ⟨lane,log,execute_iff.mp ran⟩
      | none => rw [ran] at exec;cases exec
    · cases ok
  · intro ok
    have all : p.source.lanes.all p.verify = true := by
      apply (Values.checked_all _ _).mpr
      intro e mem
      obtain ⟨lane,log,exec⟩ := ok.each e mem
      rw [Program.verify,lane,execute_iff.mpr exec]
      rfl
    rw [all,decide_eq_true ok.positive,ok.probes]
    rfl

structure Witnessed (p : Program) (e : Element) (maker : Factory) (little : Bool)
    (h : Bytes) (log : Log) : Prop where
  sizing : TypedArraySetup.perform (TypedArraySetup.plan (4*e.bytes) maker) ⟨0,0⟩ =
      some ⟨4*e.bytes,TypedArraySetup.maximum (4*e.bytes) maker⟩
  count : (layout e maker).length = some 4
  inside : (span e little).start + (span e little).width ≤ 4 * e.bytes
  integer : (format e).floating = false
  gate : ∀ c ∈ p.code, AtomicAccess.access c.step.operation
    ⟨some (layout e maker),p.source.sharedStorage⟩ firstIndex () =
      (.ok ⟨layout e maker,0,0⟩,())
  order : log.records.map Record.call = p.code
  bytes : Serial (format e) (span e little) log.records h (commit (span e little) log.records h)
  final : (span e little).read (commit (span e little) log.records h) = log.final

theorem Runs.memory (ok : Runs strict p n) (mem : e ∈ p.source.lanes)
    (selected : maker ∈ p.source.factories) (little : Bool)
    (start : (span e little).read h = 0) :
    ∃ log, Witnessed p e maker little h log := by
  obtain ⟨kind,log,exec⟩ := ok.each e mem
  obtain ⟨size,len⟩ := configured p.source selected e
  obtain ⟨bytes,final⟩ := exec.realized (width e little) start
  exact ⟨log,size,len,within ..,lane_integer kind,fun c _ => accessible c.step kind _ _,
    exec.sequence,bytes,final⟩

theorem Runs.start (ok : Runs strict p n) (mem : e ∈ p.source.lanes)
    (selected : maker ∈ p.source.factories) (little : Bool) :
    ∃ log, Witnessed p e maker little zeros log :=
  ok.memory mem selected little (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)

theorem Witnessed.framed (ok : Witnessed p e maker little h log)
    (away : (span e little).Apart b) :
    b.read (commit (span e little) log.records h) = b.read h :=
  ok.bytes.frame away

theorem Witnessed.observed (ok : Witnessed p e maker little h log)
    (member : r ∈ log.records) :
    r.Checked (format e) ∧ r.call.check.Observed ((format e).box r.reply.result) :=
  (ok.bytes.replay (width e little)).entry member

theorem Witnessed.replay (ok : Witnessed p e maker little h log) :
    Executes (format e) p.code ((span e little).read h) log := by
  have steps := ok.bytes.replay (width e little)
  rw [ok.order,ok.final] at steps
  exact steps

theorem Witnessed.determinate (x : Witnessed p e m l h a) (y : Witnessed p e n b k z)
    (eq : (span e l).read h = (span e b).read k) : a = z := by
  have steps := x.replay
  rw [eq] at steps
  exact steps.unique y.replay

theorem Witnessed.event_count (ok : Witnessed p e maker little h log) :
    (events p.source.sharedStorage (format e) (span e little) log.records).length =
      if p.source.sharedStorage then p.code.length else 0 := by
  rw [events_count,← ok.order,List.length_map]

end JsProof.Test262.AtomicCell
