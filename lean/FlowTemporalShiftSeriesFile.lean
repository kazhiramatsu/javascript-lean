import FlowTemporalShiftSeriesPost

/-!
The initial Context supplies the two methods, their callable targets, the
constructor, the factory and clean prototypes. Bindings initially contain
no values. The projection includes every intermediate allocation, both
ambient strictness modes and the original concrete witness heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

def File (strict : Bool) (p : TemporalShiftSeries.Program) :=
  enabled p.family = true ∧ Read.family p.steps = some p.family ∧
    ∀ (S : Type) m (w : World S), Context m p.family w →
      ∃ z, Executes strict m p.family w [] (fun _ => 0) p.steps z ∧ Frame w z (count p.steps)

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨active,read,all⟩
    refine ⟨active,read,?_⟩
    intro S m w ctx
    obtain ⟨z,run,frame⟩ := all S m w ctx
    exact ⟨z,execution_iff.mp run,frame.extendsHeap⟩
  · rintro ⟨active,read,all⟩
    refine ⟨active,read,?_⟩
    intro S m w ctx
    obtain ⟨z,run,_⟩ := all S m w ctx
    exact ⟨z,execution_iff.mpr run,run_frame run⟩

theorem constructed (strict : Bool) (agree : Read.family p.steps = some p.family)
    (ok : TemporalShiftSeries.check p = true) : File strict p := by
  rw [TemporalShiftSeries.check,Bool.and_eq_true] at ok
  refine ⟨ok.1,agree,?_⟩
  intro S m w ctx
  have empty : Locals m w [] (fun _ => 0) := fun _ _ hit => by cases hit
  obtain ⟨_,z,eq,_,_,frame,_⟩ := canonical_result strict ctx empty ok.2
  exact ⟨z,execution_iff.mpr (computed.mp eq),frame⟩

def Realized (strict : Bool) (p : TemporalShiftSeries.Program) :=
  ∃ z, Executes strict (host p.family) p.family (world p.family) [] (fun _ => 0) p.steps z ∧
    Frame (world p.family) z (count p.steps)

theorem realized (valid : File strict p) : Realized strict p :=
  valid.2.2 _ _ _ (witness _)

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith TemporalShiftSeries.lexAll strict effective ts ∧
    TemporalShiftSeries.parse ts = some p ∧ File strict p ∧ Realized strict p

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalShiftSeries.Certified strict effective := by
  constructor
  · rintro ⟨ts,p,lex,parse,valid,z,run,frame⟩
    exact ⟨ts,p,lex,parse,file_iff.mp valid,z,execution_iff.mp run,frame.extendsHeap⟩
  · rintro ⟨ts,p,lex,parse,valid,z,run,_⟩
    exact ⟨ts,p,lex,parse,file_iff.mpr valid,z,execution_iff.mpr run,run_frame run⟩

theorem prove {src header body : String} {ts : TemporalShiftSeries.Tokens}
    {p : TemporalShiftSeries.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TemporalShiftSeries.lexAll body = .ok ts)
    (parsed : TemporalShiftSeries.parse ts = some p)
    (ok : TemporalShiftSeries.check p = true) (strict : Bool) :
    Certified strict (script strict src) := by
  have result := constructed strict (chosen parsed) ok
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,result,realized result⟩

end JsProof.Test262.TemporalShiftSeriesComposition
