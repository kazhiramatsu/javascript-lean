import Test262ClassicForEmptyRead

/-!
Universal countdown and scope proofs for the source-derived counter. In the direct profile the reader fixes the expected value to undefined. The eval profile checks the parsed SameValue operand independently of the diagnostic text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForEmpty
open ForOf (Scalar)
open ClassicFor (Execution)

/-- The initial counter value is discarded by the initializer. Compute the
normal completion from the proved endpoint rather than unfolding limit steps. -/
def check (p : Program) : Bool :=
  decide (p.limit ≤ 1000) &&
    Harness.same (returned .edition16 p.limit).datum p.expected.datum

structure Observed (kind : Context) (strict : Bool) (p : Program) : Prop where
  bound : p.limit ≤ 1000
  trace : ∀ initial, Execution (loop .edition16 p.limit) [] (p.limit+1) initial (last .edition16 p.limit)
  view : CounterView kind strict p
  final : (last .edition16 p.limit).exit.finish = .normal (some .undef)
  matched : Harness.same .undef p.expected.datum = true

theorem check_iff (kind strict) {p : Program} : check p = true ↔ Observed kind strict p := by
  rw [check,Bool.and_eq_true]
  refine ⟨fun ok => ?_,fun h => ⟨decide_eq_true h.bound,h.matched⟩⟩
  have small := of_decide_eq_true ok.1
  exact ⟨small,execution .edition16 p.limit,counters small kind strict,rfl,ok.2⟩

theorem Observed.completes {kind strict p} (h : Observed kind strict p) (initial fuel : Nat) :
    (ClassicFor.run (loop .edition16 p.limit) [] fuel initial =
      some (last .edition16 p.limit) ↔ p.limit+1 ≤ fuel) ∧
    (ClassicFor.run (loop .edition16 p.limit) [] fuel initial = none ↔ fuel ≤ p.limit) :=
  ⟨((h.trace initial).exact fuel).1, ((h.trace initial).exact fuel).2.trans Nat.lt_succ_iff⟩

def Pass (kind : Context) (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ read kind ts = some p ∧
    (kind = .nested → Decoded ts p) ∧ Observed kind strict p

theorem pass_both {kind} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read kind ts = some p)
    (ok : check p = true) (strict : Bool) : Pass kind strict (script strict raw) := by
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,?_,(check_iff _ _).mp ok⟩
  intro mode
  subst kind
  exact decoded parsed

theorem replay {kind strict src} (ok : Pass kind strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ read kind ts = some p ∧ check p = true := by
  obtain ⟨ts,p,toks,parsed,_,m⟩ := ok
  exact ⟨ts,p,toks,parsed,(check_iff _ _).mpr m⟩

theorem eval_result {strict src} (ok : Pass .nested strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Decoded ts p ∧
      (last .edition16 p.limit).exit.finish = .normal (some .undef) ∧
      p.expected.datum = .undef ∧ CounterView .nested strict p := by
  obtain ⟨ts,p,toks,_,inner,m⟩ := ok
  exact ⟨ts,p,toks,inner rfl,m.final,((Harness.same_iff _ _).mp m.matched).symm,m.view⟩

end JsProof.Test262.ClassicForEmpty
