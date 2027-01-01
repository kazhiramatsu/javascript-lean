import FlowTemporalBoundaryHidden

/-!
Calendar boundary scripts. Both source presentations use the original
lexical and static conditions. The 32-step search in ready is sufficient
for a certificate, while the VM follows a finite path of arbitrary length.

execution_iff relates the same output environment, world, and calendar
store in every initially live realm with the required iterator methods.
It implies a frame rule for existing objects, and variation demonstrates
why it cannot imply uniqueness of the entire output world. In particular,
the final iterator record leaves the symbol supply outside the observed
state. Each fixed input to the VM still has a unique outcome.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBuiltin (Target)
open TemporalBoundary (Live Checked Verified target ready)
open TemporalBoundary.Dense (Methods)

structure File (strict : Bool) (pr : TemporalBoundary.Program) : Prop where
  constructor : (Target.ctor "Duration").Listed
  negate : (Target.method "Duration" true "negated").Listed
  factory : pr.params.factory.Listed
  method : (target pr.params pr.sub).Listed
  count : "daysInMonth" ∈ TemporalAPI.getters pr.params.kind.family.name
  day : "day" ∈ TemporalAPI.getters pr.params.kind.family.name
  possible : Live TemporalBoundary.Example.realm pr.params (TemporalBoundary.Example.world pr.params) ∧
    Methods TemporalBoundary.Example.realm (TemporalBoundary.Example.world pr.params)
  inputs : Checked pr
  runAll : ∀ (S : Type) (r : Host) (w : World S) (a : Calendars),
    Live r pr.params w → Methods r w → ∃ g t b, TemporalDense.Pass (run strict r pr g) w a t b

theorem file_iff : File strict pr ↔ Verified strict pr := by
  constructor
  · intro h
    refine ⟨h.constructor,h.negate,h.factory,h.method,h.count,h.day,h.possible,h.inputs,?_⟩
    intro S r w a live methods
    obtain ⟨g,t,b,ok⟩ := h.runAll S r w a live methods
    exact ⟨g,t,b,(execution_iff live methods).mp ok⟩
  · intro h
    refine ⟨h.constructor,h.negate,h.factory,h.method,h.count,h.day,h.possible,h.inputs,?_⟩
    intro S r w a live methods
    obtain ⟨g,t,b,ok⟩ := h.run S r w a live methods
    exact ⟨g,t,b,(execution_iff live methods).mpr ok⟩

theorem concrete_variation (file : File strict pr) :
    ∃ g t b u, TemporalDense.Pass (run strict TemporalBoundary.Example.realm pr g)
        (TemporalBoundary.Example.world pr.params) (fun _ => none) t b ∧
      TemporalDense.Pass (run strict TemporalBoundary.Example.realm pr g)
        (TemporalBoundary.Example.world pr.params) (fun _ => none) u b ∧
      u.heap = t.heap ∧ u.internal = t.internal ∧ u ≠ t := by
  obtain ⟨g,t,b,ran⟩ := file.runAll _ _ _ (fun _ => none) file.possible.1 file.possible.2
  obtain ⟨u,other,same,internal,ne⟩ := variation ran
  exact ⟨g,t,b,u,ran,other,same,internal,ne⟩

def Pass (mode : Bool) (effective : String) : Prop :=
  ∃ header body tokens pr, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells TemporalBoundary.Fragments.read true tokens body ∧
    TemporalBoundary.Fragments.assemble tokens = some pr ∧ File mode pr

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalBoundary.Fragments.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => file_iff

theorem pass {src header body : String} (cert : TemporalBoundary.Fragments.Certificate body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TemporalBoundary.Fragments.pass cert bind comment strict)

def Whole (mode : Bool) (effective : String) : Prop :=
  ∃ ts pr, LexedWith TemporalBoundary.lexAll mode effective ts ∧
    TemporalBoundary.parse ts = some pr ∧ File mode pr

theorem whole_iff {effective : String} :
    Whole strict effective ↔ TemporalBoundary.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

end JsProof.Test262.TemporalBoundaryComposition
