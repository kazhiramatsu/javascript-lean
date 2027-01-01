import FlowTemporalSpanSeriesCanonical

/-!
A host supplies a realm with the selected method, the two allocation paths
and pristine options. The file judgment covers every such host and also
constructs a concrete World Unit witness.

For unrestricted Runs, Held constrains the payload alone (offset_unobserved).
The exact correspondence therefore quantifies over reference offsets, with
the same initial and final worlds. For checked programs, canonical_result
computes one such trace directly from the inputs and propagates declaration
offsets. Determinism is for a fixed annotation, not for arbitrary offset
choices of the older relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeriesComposition
open Objects Objects.Temporal TemporalSpanSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound Env Context)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalShiftSeries (Host Api)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u v z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict since : Bool} {q : Query} {s : Units}
  {d : Duration} {ctx : Context} {loc dest : Env ObjectId} {bag : Bag} {sys : Machine S}
  {arg : Operand} {p : TemporalSpanSeries.Program} {src : Source} {x : String} {value : V}

def File (strict : Bool) (p : TemporalSpanSeries.Program) :=
  p.context.site.target.Listed ∧ p.steps.any Instruction.tests = true ∧
    ∀ (S : Type) (m : Host) fn (w : World S), Home m fn p.context w →
      ∃ z, Executes strict p.context m fn [] p.steps w z

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨listed,test,all⟩
    refine ⟨listed,test,?_⟩
    intro S m fn w home
    obtain ⟨z,exec⟩ := all S m fn w home
    have run := execution_iff.mp exec
    exact ⟨z,run,(post run).1⟩
  · rintro ⟨listed,test,all⟩
    refine ⟨listed,test,?_⟩
    intro S m fn w home
    obtain ⟨z,run,_⟩ := all S m fn w home
    exact ⟨z,execution_iff.mpr run⟩

theorem constructed (strict : Bool) (ok : TemporalSpanSeries.check p = true) : File strict p := by
  simp only [TemporalSpanSeries.check,Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,?_⟩
  intro S m fn w home
  obtain ⟨dest,z,seg⟩ := progress strict home .nil ok.2
  exact ⟨z,_,dest,erase_offsets,seg⟩

def Realized (strict : Bool) (p : TemporalSpanSeries.Program) :=
  ∃ m fn, ∃ w z : World Unit, Home m fn p.context w ∧
    Executes strict p.context m fn [] p.steps w z ∧ w.extendsHeap z ∧
    z.heap.nodes.length = w.heap.nodes.length + count p.steps ∧ z.symbol = w.symbol

theorem realized (h : File strict p) : Realized strict p := by
  have home := here p.context
  obtain ⟨z,run⟩ := h.2.2 _ _ _ _ home
  exact ⟨_,_,_,z,home,run,post (execution_iff.mp run)⟩

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith TemporalSpanSeries.lexAll strict effective ts ∧ TemporalSpanSeries.parse ts = some p ∧ File strict p ∧
    Realized strict p

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalSpanSeries.Certified strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,valid,m,fn,w,z,home,run,ext,_⟩
    exact ⟨ts,p,lex,read,file_iff.mp valid,m,fn,w,z,home,execution_iff.mp run,ext⟩
  · rintro ⟨ts,p,lex,read,valid,m,fn,w,z,home,run,_⟩
    exact ⟨ts,p,lex,read,file_iff.mpr valid,m,fn,w,z,home,execution_iff.mpr run,post run⟩

theorem prove {src header body : String} {ts : TemporalLex.Tokens} {p : TemporalSpanSeries.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalSpanSeries.lexAll body = .ok ts) (parsed : TemporalSpanSeries.parse ts = some p)
    (ok : TemporalSpanSeries.check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := constructed strict ok
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,realized proof⟩

end JsProof.Test262.TemporalSpanSeriesComposition
