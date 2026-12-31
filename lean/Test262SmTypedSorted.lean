import Test262SmTypedSortedRead

/-!
Both loops execute in script order. Every common length gives two independent allocation, store, sort and readback histories with one unobservable endianness choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSorted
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


def approved (p : Program) :=
  decide (2 ≤ p.ascending ∧ p.ascending ≤ 256 ∧ 2 ≤ p.descending ∧ p.descending ≤ 256)

structure Runs (p : Program) : Prop where
  sizes : 2 ≤ p.ascending ∧ p.ascending ≤ 256 ∧ 2 ≤ p.descending ∧ p.descending ≤ 256
  ascending : ∀ le, Series false le p.ascending (triangle p.ascending)
  descending : ∀ le, Series true le p.descending (triangle p.descending)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,series h.2.1 false,series h.2.2.2 true⟩,fun run => run.sizes⟩

theorem Runs.sorted (ok : Runs p) (le : Bool) (length : n < p.ascending) (also : n < p.descending) :
    ∃ a b c d, Row false n le a b ∧ Row true n le c d := by
  obtain ⟨a,b,asc⟩ := (ok.ascending le).each length
  obtain ⟨c,d,desc⟩ := (ok.descending le).each also
  exact ⟨a,b,c,d,asc,desc⟩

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

end JsProof.Test262.SmTypedSorted
