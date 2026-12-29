import Test262AtomicViewsBoundary

/-!
A single pair of buffers is shared by all the callbacks in harness order.
Abstract checks for each constructor replay sequentially without resetting
storage, including differently sized views of an earlier constructor's bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

structure Program where
  big : Bool
  front : List Instruction
  boundary : Boundary
  deriving Lean.ToExpr, Repr

def Program.code (p : Program) := p.front ++ p.boundary.body generators
def Program.probes (p : Program) :=
  (kinds p.big).length * ((p.front.filter Instruction.assertion).length + generators.length)

def Program.checkLane (p : Program) (e : Element) :=
  lane e && decide ((format e).big = p.big) &&
  (execute e {} p.front).isSome && (p.boundary.probe e).isSome

structure Ready (p : Program) (e : Element) : Prop where
  integer : lane e = true
  family : (format e).big = p.big
  front : ∃ t, Executed e {} p.front t
  boundary : ∃ r, p.boundary.probe e = some r

theorem found_iff {x : Option α} : x.isSome = true ↔ ∃ y, x = some y := by
  cases x with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨_,no⟩; cases no
  | some a => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩

theorem ready_iff : Program.checkLane p e = true ↔ Ready p e := by
  rw [Program.checkLane,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨integer,family⟩,front⟩,boundary⟩
    obtain ⟨t,ran⟩ := found_iff.mp front
    exact ⟨integer,of_decide_eq_true family,⟨t,execute_iff.mp ran⟩,
      found_iff.mp boundary⟩
  · rintro ⟨integer,family,⟨t,ran⟩,boundary⟩
    exact ⟨⟨⟨integer,decide_eq_true family⟩,
      found_iff.mpr ⟨t,execute_iff.mpr ran⟩⟩,
      found_iff.mpr boundary⟩

theorem Ready.whole (ok : Ready p e) (little : Bool) (h : Bytes) :
    ∃ t, History e little h p.code t := by
  obtain ⟨_,executed⟩ := ok.front
  obtain ⟨k,steps,_⟩ := executed.realize ok.integer (fresh e little h)
  obtain ⟨_,ran⟩ := ok.boundary
  obtain ⟨t,tail⟩ := (verified ran).loop little generators k
  exact ⟨t,steps.append tail⟩

theorem Ready.indices (ok : Ready p e) (g : Generator) :
    ∃ n, g.raw = some n ∧ AtomicAccess.numberIndex n = .ok g.index ∧
      ∀ op ∈ [Step.write true p.boundary.stored,p.boundary.op],
        AtomicAccess.access op.operation ⟨some (layout e true),true⟩ (indexOf n) () =
          (.ok ⟨layout e true,g.index,g.index*e.bytes+32⟩,()) :=
  g.reused ok.integer _ _

theorem Ready.gate (ok : Ready p e) (s : Step) (valid : i < 20) :
    AtomicAccess.access s.operation ⟨some (layout e true),true⟩ (indexOf (.ofNat i)) () =
      (.ok ⟨layout e true,i,i*e.bytes+32⟩,()) :=
  accessible s ok.integer (literal_index valid) valid

inductive Visits (code : List Instruction) (little : Bool) : List Element → Bytes → Bytes → Prop where
  | nil : Visits code little [] h h
  | cons : History e little h code k → Visits code little es k t →
      Visits code little (e::es) h t

theorem Visits.unique (first : Visits code little es h t) (second : Visits code little es h u) :
    t = u := by
  induction first with
  | nil => cases second; rfl
  | cons head _ ih =>
    cases second with
    | cons next rest =>
      cases head.unique next
      exact ih rest

theorem Visits.preserves (ok : Visits code little es h t)
    (away : ∀ e ∈ es, (comparison e little).Apart slot ∧
      ∀ i, i < 20 → (span e little i).Apart slot) : slot.read t = slot.read h := by
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨ctrl,data⟩ := away _ (.head _)
    exact (ih (fun e mem => away e (.tail _ mem))).trans (first.framed data ctrl)

def run (_strict : Bool) (p : Program) : Option Nat :=
  if (kinds p.big).all p.checkLane then some p.probes else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  ready : ∀ e ∈ kinds p.big, Ready p e
  count : n = p.probes

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next all =>
      exact ⟨fun e mem => ready_iff.mp ((Values.checked_all _ _).mp all e mem),
        (Option.some.inj ok).symm⟩
    next => cases ok
  · intro ok
    have all := (Values.checked_all _ _).mpr fun e mem => ready_iff.mpr (ok.ready e mem)
    rw [all,ok.count]
    rfl

theorem Runs.sequence (ok : Runs strict p n) (little : Bool) (h : Bytes) :
    ∃ t, Visits p.code little (kinds p.big) h t := by
  have all := ok.ready
  generalize kinds p.big = es at all ⊢
  induction es generalizing h with
  | nil => exact ⟨_,.nil⟩
  | cons e es ih =>
    obtain ⟨k,first⟩ := (all e (.head _)).whole little h
    obtain ⟨t,tail⟩ := ih k (fun j mem => all j (.tail _ mem))
    exact ⟨t,.cons first tail⟩

end JsProof.Test262.AtomicViews
