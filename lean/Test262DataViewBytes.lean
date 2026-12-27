import Test262DataViewByteTrace

/-! File-level proof. An accepted program performs at least one
successful write and checks at least one assertion. The source and
execution witnesses cover both fresh Script modes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews

structure Verified (p : Program) (trace : List Event) (last : World) : Prop where
  tests : p.any assertion = true
  writes : last.writes.isEmpty = false
  run : Runs {} p trace last

variable {p : Program} {trace : List Event} {last : World}

theorem verified_iff : check p = true ↔ ∃ trace last, Verified p trace last := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨tests,ok⟩
    cases result : run {} p with
    | none => rw [result] at ok;cases ok
    | some pair =>
      obtain ⟨events,final⟩ := pair
      rw [result] at ok
      change (!final.writes.isEmpty) = true at ok
      refine ⟨_,_,tests,?_,run_iff.mp result⟩
      cases empty : final.writes.isEmpty with
      | false => rfl
      | true => rw [empty] at ok;cases ok
  · rintro ⟨_,_,ok⟩
    refine ⟨ok.tests,?_⟩
    rw [run_iff.mpr ok.run]
    dsimp only
    rw [ok.writes];rfl

theorem Verified.unique (ok : Verified p trace last)
    {events : List Event} {final : World} (other : Verified p events final) :
    trace = events ∧ last = final :=
  ok.run.unique other.run

theorem Verified.committed (ok : Verified p trace last) :
    ∃ a w, Event.wrote a w ∈ trace ∧ a.update = some w := by
  cases eq : last.writes with
  | nil => have bad := ok.writes;rw [eq] at bad;cases bad
  | cons w ws =>
    have member : w ∈ last.writes := eq ▸ List.Mem.head _
    rcases ok.run.effects.justified member with empty | ⟨a,present,updated⟩
    · cases empty
    · exact ⟨a,w,present,updated⟩

theorem Verified.canonical (ok : Verified p trace last) : Admits Update.word last.writes :=
  DataViews.canonical (ok.run.effects.valid (fun _ absent => by cases absent))

theorem Verified.read_value {earlier later : List Event} {a : Access} {v : V}
    (ok : Verified p (earlier ++ .read a v::later) last) :
    a.op.format.decode (a.span.read (replay Update.word (advance earlier []))) = v :=
  (ok.run.effects.read_at ok.canonical).2.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body trace last, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Verified body trace last

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,done⟩ := verified_iff.mp ok
  exact ⟨_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,done⟩

end JsProof.Test262.DataViewBytes
