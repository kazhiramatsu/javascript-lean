import Test262SmTypedStableRead

/-!
This profile is diagnostic. Pair the successful stable triple for every admissible exponentiation with a first-iteration countermodel outside that window.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedStable
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries


def Domain (p : Program) :=
  2 ≤ p.start ∧ p.start ≤ p.stop ∧ p.stop ≤ 10 ∧ p.expected = [2,1,0]

def approved (p : Program) :=
  decide (2 ≤ p.start ∧ p.start ≤ p.stop ∧ p.stop ≤ 10 ∧ p.expected = [2,1,0])

structure Runs (p : Program) : Prop where
  domain : Domain p
  existsWindow : Window powers p.start p.stop
  success : ∀ e le, Window e p.start p.stop →
    Loop e le p.stop p.start ((p.stop+1-p.start)*3)
  counter : ∀ le, Rejected displaced p.start le
  separate : ¬ Window displaced p.start p.stop

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  constructor
  · intro h
    have bad := counterexample (Nat.le_trans h.2.1 h.2.2.1)
    exact ⟨h,realized h.1 h.2.2.1,fun _ _ => conditional_success,bad,
      distinct (bad true) h.2.1⟩
  · exact fun ok => ok.domain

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

end JsProof.Test262.SmTypedStable
