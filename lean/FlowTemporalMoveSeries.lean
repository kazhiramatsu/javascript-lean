import FlowTemporalMoveStep

/-!
VM composition is exact at every existing staged boundary. Both
directions of append preserve the full store, including the scratch
binding mode, prior references and the tested bit.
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

def compile (c : TemporalMove.Context) (xs : List TemporalMove.Statement) : Step Unit :=
  Flow.Series.compile (step c) xs

def Executes (c : TemporalMove.Context) (st : TemporalMove.Store)
    (xs : List TemporalMove.Statement) (last : TemporalMove.Store) : Prop :=
  Trace (compile c xs) st () last

theorem series_iff :
    Runs sys (compile c xs) st () last ↔ run c st xs = some last := by
  unfold compile
  induction xs generalizing st with
  | nil => rw [Flow.Series.empty,run,Option.some.injEq]
  | cons x xs ih =>
    rw [Flow.Series.cons,run]
    constructor
    · rintro ⟨_,one,many⟩
      rw [step_iff.mp one]
      exact ih.mp many
    · intro ok
      obtain ⟨_,hit,rest⟩ := Shift.unpack ok
      exact ⟨_,step_iff.mpr hit,ih.mpr rest⟩

theorem executes_iff : Executes c st xs last ↔ run c st xs = some last :=
  trace_iff.trans series_iff

theorem segment_iff : Executes c st xs last ↔ Staged.Segment c st xs last :=
  ⟨fun run => ⟨executes_iff.mp run⟩,fun ok => executes_iff.mpr ok.runOK⟩

theorem append :
    Executes c st (xs ++ ys) last ↔ ∃ mid, Executes c st xs mid ∧ Executes c mid ys last :=
  Flow.Series.trace_append

theorem cons :
    Executes c st (head::xs) last ↔
      ∃ mid, Trace (step c head) st () mid ∧ Executes c mid xs last := by
  rw [Executes,trace_iff,compile,Flow.Series.cons]
  exact exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

theorem empty : Executes c st [] last ↔ st = last := trace_iff.trans Flow.Series.empty

theorem unique (ran : Executes c st xs mid) (other : Executes c st xs last) : mid = last :=
  Option.some.inj ((executes_iff.mp ran).symm.trans (executes_iff.mp other))

theorem boundary (first : Executes c st xs mid) :
    Executes c st (xs ++ ys) last ↔ Executes c mid ys last := by
  rw [append]
  constructor
  · rintro ⟨_,prior,tail⟩
    cases unique first prior
    exact tail
  · intro tail; exact ⟨_,first,tail⟩

theorem verify_iff : verify c xs = true ↔
    separated xs = true ∧ ∃ last, Executes c {} xs last ∧ last.tested = true := by
  rw [verify,Bool.and_eq_true]
  constructor
  · rintro ⟨sep,ok⟩
    cases hit : run c {} xs with
    | none => rw [hit] at ok; cases ok
    | some last => rw [hit] at ok; exact ⟨sep,_,executes_iff.mpr hit,ok⟩
  · rintro ⟨sep,_,ran,checked⟩
    rw [executes_iff.mp ran]
    exact ⟨sep,checked⟩

end JsProof.Test262.TemporalMoveComposition
