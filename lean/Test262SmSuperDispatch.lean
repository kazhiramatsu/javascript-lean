import Test262SmSuperDispatchStep

/-!
A Script must contain an observation. Successful strict and non-strict runs have the same class operations and assertion results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

def probes : Program → Nat
  | [] => 0
  | a::p => cost a + probes p

theorem Steps.count {s p t} (ok : Steps s p t) (ready : Ready s.errors) :
    t.probes = s.probes + probes p := by
  induction ok with
  | done => rfl
  | more first _ rest =>
    have effect := first.effects ready
    rw [rest effect.1,effect.2,probes,Nat.add_assoc]

def approved (p : Program) : Bool :=
  match run initial p with
  | none => false
  | some t => decide (0 < t.probes)

def Runs (p : Program) := ∃ t, Steps initial p t ∧ 0 < t.probes

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro h
    unfold approved at h
    cases done : run initial p with
    | none => rw [done] at h;cases h
    | some t =>
      rw [done] at h
      exact ⟨_,(run_iff SmIntrinsicError.initial).mp done,of_decide_eq_true h⟩
  · rintro ⟨t,steps,positive⟩
    rw [approved,(run_iff SmIntrinsicError.initial).mpr steps]
    exact decide_eq_true positive

theorem Runs.nonempty {p} (ok : Runs p) : 0 < probes p := by
  obtain ⟨t,steps,positive⟩ := ok
  rw [steps.count SmIntrinsicError.initial] at positive
  change 0 < 0 + _ at positive
  rw [Nat.zero_add] at positive
  exact positive

theorem Runs.unique {p t u} (left : Steps initial p t) (right : Steps initial p u) : t = u :=
  Option.some.inj (((run_iff SmIntrinsicError.initial).mpr left).symm.trans
    ((run_iff SmIntrinsicError.initial).mpr right))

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

end JsProof.Test262.SmSuperDispatch
