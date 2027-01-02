import FlowTypedSetBigIntChain

/-! The initial view and each subsequent write prefix are realized
through the same factory and concrete element type. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigIntComposition
open TypedSetBigInt
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSetPrimitive (State)
open TypedSetStore (Edits image Concrete Representative)
open TypedSetStoreComposition (buildBoth both_iff assertResult assert_iff)
open TypedSetGateComposition (Linked)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (expect expect_iff)
open TypedSequencePlans (Eventually)
open Flow.Linear (Code effect fetch require isolate)
open GeneratorMeta (V)
open Values (Number)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {n fuel : Nat} {old next last : Edits}
  {x y : Number} {cmd : Command} {ans : Answer} {z u : End State}
  {cs ds : List Command} {p : TypedSetBigInt.Program}
open TypedTransferPlans (each)
open TypedArraySetup (factories)
variable {fs : List Factory}

def setup (p : TypedSetBigInt.Program) (f : Factory) (e : Element) : Code Unit Unit :=
  (expect (p.steps.isEmpty = false)).bind fun _ =>
    buildBoth (initialCells p.count) [] e f

def Paths (p : TypedSetBigInt.Program) (f : Factory) (e : Element) :=
  Representative (ops e p.count) p.count e f ∧ Methods e p.count f ∧
  ∀ x, ∃ last, Eventually (fun fuel => Chain e p.count f x fuel p.steps [] last)

theorem visit_iff : (Trace (setup p f e) () () () ∧ Paths p f e) ↔ Visit p e f := by
  rw [setup,followed,expect_iff]
  constructor
  · rintro ⟨⟨ok,build⟩,repr,methods,runs⟩
    refine ⟨fun no => ?_,repr,both_iff.mp ⟨build,methods⟩,(chain_iff methods).mp runs⟩
    rw [no] at ok; cases ok
  · intro ok
    obtain ⟨build,method⟩ := both_iff.mpr ok.zeroed
    refine ⟨⟨?_,build⟩,ok.layout,method,(chain_iff method).mpr ok.calls⟩
    cases hit : p.steps with
    | nil => exact False.elim (ok.active hit)
    | cons => rfl

def Schedule (p : TypedSetBigInt.Program) (fs : List Factory) :=
  let kinds := Family.big.elements true
  Trace (TypedArrayVisits.table (setup p) kinds fs) () (TypedArrayVisits.expected kinds fs) () ∧
  ∀ f ∈ fs, ∀ e ∈ kinds, Paths p f e

theorem schedule_iff : Schedule p fs ↔ All p fs := by
  have loop : All p fs ↔ ∀ f ∈ fs, Visits (Visit p · f) (Family.big.elements true) := by
    apply each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  unfold Schedule
  dsimp only
  rw [loop,TypedArrayVisits.all_steps]
  constructor
  · rintro ⟨runs,side⟩ f m
    exact TypedArrayFamily.visits_iff.mpr fun e k => visit_iff.mp ⟨runs f m e k,side f m e k⟩
  · intro all
    have steps := fun f m e k => visit_iff.mpr (TypedArrayFamily.visits_iff.mp (all f m) e k)
    exact ⟨fun f m e k => (steps f m e k).1,fun f m e k => (steps f m e k).2⟩

def Checked (p : TypedSetBigInt.Program) := ∀ flags, Schedule p (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ok flags => schedule_iff.mp (ok flags),fun ok flags => schedule_iff.mpr (ok flags)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetBigInt.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetBigInt.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetBigIntComposition
