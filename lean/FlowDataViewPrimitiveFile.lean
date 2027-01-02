import FlowDataViewPrimitiveScript

/-!
A nonempty set of primitive-index tests shares the setup memory and
targets a bound view. The proof captures the same complete evidence as
the source model, including all conversion heaps and observed events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewPrimitiveComposition
open Objects Objects.DataViews DataViewPrimitive Flow.Linear
open DataViewBytes (World Event)
open DataViewFlow (Trace)
variable {p : DataViewPrimitive.Program} {w u : World} {id : ObjectId} {t : Test}
  {r : Reply} {e : Event} {ts : List Test} {events : List Event} {evidence : Evidence}
  {slot : Slot} {strict : Bool}


structure File (p : DataViewPrimitive.Program) (events : List Event) (w : World)
    (id : ObjectId) (evidence : Evidence) : Prop where
  tests : p.tests.isEmpty = false
  prepare : Trace (DataViewBytesComposition.program (setup p)) {} events w
  target : w.scope.target p.scope.view = some id
  bound : ∃ slot, SlotAt w id slot
  run : Trace (trials id p.tests) w evidence w

theorem file_iff : File p events w id evidence ↔ Verified p events w id evidence := by
  constructor
  · intro f
    obtain ⟨slot,hit⟩ := f.bound
    exact ⟨f.tests,DataViewBytesComposition.script_iff.mp f.prepare,f.target,⟨slot,hit⟩,
      ((trials_iff hit).mp f.run).1⟩
  · intro f
    obtain ⟨slot,hit⟩ := f.slot
    exact ⟨f.tests,DataViewBytesComposition.script_iff.mpr f.prepared,f.target,⟨slot,hit⟩,
      (trials_iff hit).mpr ⟨f.all,rfl⟩⟩

theorem check_iff : check p = true ↔ ∃ events w id evidence, File p events w id evidence :=
  verified_iff.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => file_iff.symm)

theorem read_uniform (ok : File p events w id evidence) {a : Access}
    {value : Objects.Value} (seen : (r,Event.read a value) ∈ evidence)
    {pick : Encoding} (valid : Admits pick w.writes) :
    a.op.format.decode (a.span.read (replay pick w.writes)) = value := by
  obtain ⟨_,_,one⟩ := (file_iff.mp ok).all.each seen
  exact (one.read_value valid).2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p events w id evidence, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ File p events w id evidence

theorem pass_iff {effective : String} : Pass strict effective ↔ DataViewPrimitive.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewPrimitive.Program} (bind : src = header ++ body)
    (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨_,_,_,_,done⟩ := check_iff.mp ok
  exact ⟨_,_,_,_,_,_,_,_,lexedWith _ bind comment tokens strict,parsed,done⟩

end JsProof.Test262.DataViewPrimitiveComposition
