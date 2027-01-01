import FlowTemporalMoveSeries

/-!
The same declaration plans apply in both Script modes. The first
sequence installs lexical constants, and the second declares the
optional global var. Existing lexical cells block either phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}

variable {e f : Env} {keys : List Key} {target : Object}

def declare (strict : Bool) (kind : TopLevel.Kind) (k : Key) : Code Env Unit :=
  .action (fun e => (e.declare (.script strict) k kind).map (fun f => ((),f)))
    "invalid Temporal declaration"

theorem declare_iff {kind : TopLevel.Kind} :
    Trace (declare strict kind k) e () f ↔ e.declare (.script strict) k kind = some f := by
  rw [trace_iff,declare,Runs.action_iff]
  cases e.declare (.script strict) k kind with
  | none => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | some _ => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

def declarations (strict : Bool) (kind : TopLevel.Kind) (keys : List Key) : Code Env Unit :=
  Flow.Series.compile (declare strict kind) keys

theorem head_iff {kind : TopLevel.Kind} :
    Trace (declarations strict kind (k::keys)) e () f ↔
      ∃ mid, e.declare (.script strict) k kind = some mid ∧
        Trace (declarations strict kind keys) mid () f := by
  rw [trace_iff,declarations,Flow.Series.cons]
  exact exists_congr fun _ => and_congr (trace_iff.symm.trans declare_iff) trace_iff.symm

theorem constants_iff :
    Trace (declarations strict .constant keys) e () f ↔
      TemporalDay.Declare (.script strict) e keys f := by
  induction keys generalizing e with
  | nil =>
    rw [trace_iff,declarations,Flow.Series.empty]
    exact ⟨fun h => by cases h; exact .done,fun ok => by cases ok; rfl⟩
  | cons k keys ih =>
    rw [head_iff]
    constructor
    · rintro ⟨_,first,rest⟩; exact .more first (ih.mp rest)
    · intro ok; cases ok with | more first rest => exact ⟨_,first,ih.mpr rest⟩

theorem globals_iff :
    Trace (declarations strict .variable keys) e () f ↔ TemporalChain.Declare strict e keys f := by
  induction keys generalizing e with
  | nil =>
    rw [trace_iff,declarations,Flow.Series.empty]
    exact ⟨fun h => by cases h; exact .done,fun ok => by cases ok; rfl⟩
  | cons k keys ih =>
    rw [head_iff]
    constructor
    · rintro ⟨_,first,rest⟩; exact .more first (ih.mp rest)
    · intro ok; cases ok with | more first rest => exact ⟨_,first,ih.mpr rest⟩

def prepare (strict : Bool) (xs : List TemporalMove.Statement) : Code Env Unit :=
  (declarations strict .constant (names xs)).bind fun _ =>
    declarations strict .variable (globals xs)

theorem prepare_iff :
    Trace (prepare strict xs) ⟨target,[]⟩ () f ↔ Prepared strict xs target f := by
  rw [trace_iff,prepare,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,one,two⟩
    exact ⟨_,constants_iff.mp (trace_iff.mpr one),globals_iff.mp (trace_iff.mpr two)⟩
  · rintro ⟨_,one,two⟩
    exact ⟨_,_,trace_iff.mp (constants_iff.mpr one),trace_iff.mp (globals_iff.mpr two)⟩

end JsProof.Test262.TemporalMoveComposition
