import Test262SmTypedOffsetRead

/-!
All shell constructors, both method identities, all indexed writes, both assertion readbacks and all admissible replay choices. The count includes the wrapper's two backing identity assertions per shared constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


def approved (p : Program) :=
  decide (0 < p.count ∧ p.count ≤ 1024 ∧ p.slots = p.count+1 ∧ p.expected = 1)
    && widths p.slots

structure Runs (p : Program) : Prop where
  geometry : 0 < p.count ∧ p.count ≤ 1024 ∧ p.slots = p.count+1 ∧ p.expected = 1
  capacity : ∀ e, Fits e p.slots
  methods : Methods
  all : Each .any (Row p.count)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,widths_iff]
  constructor
  · rintro ⟨bound,fit⟩
    refine ⟨bound,fit,methods,each_iff.mpr ?_⟩
    intro c mem
    exact row mem bound.2.1 (by rw [←bound.2.2.1];exact fit _)
  · intro ok;exact ⟨ok.geometry,ok.capacity⟩

theorem Runs.forEach (ok : Runs p) (mem : c ∈ roster .any) (le : Bool) :
    ∃ s t u, Twice (mark c p.count) (area c p.count) p.count le s t u ∧
      Inner (mark c p.count) (layout c p.count) (SmTypedOffset.capacity c p.count) p.count le s u :=
  (each_iff.mp ok.all c mem).calls le

def comparisons : List Ctor → Nat
  | [] => 0
  | c::cs => sites.length + (if c.shared then 2 else 0) + comparisons cs

theorem counts : (roster .any).length = 20 ∧ sites.length = 2 ∧
    comparisons (roster .any) = 60 := by decide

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

end JsProof.Test262.SmTypedOffset
