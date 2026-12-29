import Test262TypedImmutableDataViewRead

/-!
A whole-source certificate for each DataView format. The writable branch is an independent contrast using the ordinary reference buffer, not a step in the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)


structure Runs (p : Program) : Prop where
  getL : DataViewTable.key ⟨false,p.format⟩ = p.left
  getR : DataViewTable.key ⟨false,p.format⟩ = p.right
  setK : DataViewTable.key ⟨true,p.format⟩ = p.setter
  setup : Prepared
  left : Reading .frozen p.format (realm p.format) (afterFirst p.format)
    (DataViews.zeroValue p.format)
  right : Reading .control p.format (afterFirst p.format) (afterBoth p.format)
    (DataViews.zeroValue p.format)
  old : Seen p.format
  fresh : Empty (cleared p.format) ∧ (cleared p.format).extra ≠ 7 ∧
    (cleared p.format).node 7 = some twice
  selected : select p.format Site.frozen.view
  refused : ∀ c : Conversions Memory, ∀ out : After,
    blocked p.format c = (.error .immutable,cleared p.format) ∧
    Gate.run out (blocked p.format c) = (.error .typeError,cleared p.format)
  asserted : Caught p.format

theorem approved_iff : approved p = true ↔ Runs p := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq,DataViewTable.lookup_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,c,prepared,lhs _,rhs _,observed _,replaced _,setter _ _,denied _,caught _⟩
  · intro r
    exact ⟨⟨r.getL,r.getR⟩,r.setK⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.effects {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Runs p ∧ Seen p.format ∧ Empty (raised (cleared p.format)).2 ∧ Writable p.format := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run,run.old,run.asserted.calls,contrast _⟩

end JsProof.Test262.TypedImmutableDataView
