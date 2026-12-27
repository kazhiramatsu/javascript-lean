import ObjectBufferCoherence
import Test262DataViewSharedRead

/-! A sequential shared-block execution. Earlier and later parts of
the trace are arbitrary. Every successful read has a coherent source
for each byte, and every coherent source gives the asserted result.
A caught failure appends no write to the memory history. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewShared
open Objects DataViews
open DataViewBytes (Event World Runs advance InBounds V)

def check (p : Program) : Bool :=
  eligible p && (DataViewBytes.run {} (project p)).isSome

structure Verified (p : Program) (trace : List Event) (last : World) : Prop where
  isolated : eligible p = true
  run : Runs {} (project p) trace last

variable {p : Program} {trace earlier later : List Event} {last : World} {a : Access}
  {v : V} {w : Update} {pick : Encoding} {bytes : Bytes}

theorem verified_iff : check p = true ↔ ∃ trace last, Verified p trace last := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨allowed,yes⟩
    cases result : DataViewBytes.run {} (project p) with
    | none => rw [result] at yes;cases yes
    | some pair =>
      obtain ⟨events,final⟩ := pair
      exact ⟨_,_,allowed,DataViewBytes.run_iff.mp result⟩
  · rintro ⟨_,_,ok⟩
    exact ⟨ok.isolated,by rw [DataViewBytes.run_iff.mpr ok.run];rfl⟩

theorem Verified.unique (ok : Verified p trace last)
    {other : List Event} {heap : World} (alt : Verified p other heap) :
    trace = other ∧ last = heap := ok.run.unique alt.run

theorem Verified.admissible (ok : Verified p trace last) : Admits Update.word last.writes :=
  canonical (ok.run.effects.valid (fun _ missing => by cases missing))

theorem Verified.read_source (ok : Verified p (earlier ++ .read a v :: later) last)
    (valid : Admits pick last.writes)
    (coherent : Isolated.Coherent pick (advance earlier []) a.span bytes) :
    (∃ s, InBounds s a) ∧ a.op.write = false ∧ a.op.format.decode (a.span.read bytes) = v := by
  obtain ⟨safe,mode,observed⟩ := ok.run.effects.read_at valid
  exact ⟨safe,mode,by rw [← coherent.word];exact observed⟩

theorem Verified.witness (ok : Verified p (earlier ++ .read a v :: later) last) :
    ∃ pick bytes, Admits pick last.writes ∧
      Isolated.Coherent pick (advance earlier []) a.span bytes ∧
      a.op.format.decode (a.span.read bytes) = v :=
  let source := Isolated.coherent_replay Update.word (advance earlier []) a.span
  ⟨_,_,ok.admissible,source,(ok.read_source ok.admissible source).2.2⟩

theorem Verified.write (ok : Verified p (earlier ++ .wrote a w :: later) last) :
    (∃ s, InBounds s a) ∧ a.update = some w ∧ w.Valid ∧ w ∈ last.writes ∧
    ∀ pick, Stores a.span (pick w) (replay pick (advance earlier []))
      (replay pick (advance (earlier ++ [.wrote a w]) [])) := ok.run.effects.write_at

theorem Verified.failure {why : Failure}
    (ok : Verified p (earlier ++ .failed why :: later) last) :
    advance (earlier ++ [.failed why]) [] = advance earlier [] := ok.run.effects.failed_at

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body trace last, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Verified body trace last

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,done⟩

end JsProof.Test262.DataViewShared
