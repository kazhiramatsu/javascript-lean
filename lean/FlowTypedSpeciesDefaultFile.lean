import FlowTypedSpeciesDefaultAction
import FlowTypedSpeciesVisits

/-! Default selection and inherited getter scripts use the same operations.
A successful iteration has one continuous heap trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesDefaultComposition
open TypedSpecies (Memory Began Failure original initial)
open TypedSpeciesDefault
open TypedSpeciesComposition
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {u z : Loop}
variable {xs ys : List Cmd} {p : TypedSpeciesDefault.Program}

theorem restores (ready : Prepared a.sample k f le mem) :
    Restores (command a k f le mem) :=
  fun run => ((command_iff ready).mp run).2

theorem trace_iff (ready : Prepared a.sample k f le mem) :
    Trace (command a k f le mem) h xs t ↔ Executed a k f le mem h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [nil_iff]
    constructor
    · intro eq; cases eq; exact .nil
    · intro ok; cases ok; rfl
  | cons x xs ih =>
    rw [cons_iff (restores ready)]
    constructor
    · rintro ⟨s,one,more⟩
      exact .next ((command_iff ready).mp one).1 (ih.mp more)
    · intro ok
      cases ok with
      | next first rest => exact ⟨_,(command_iff ready).mpr ⟨first,rfl⟩,ih.mpr rest⟩

theorem append_iff (ready : Prepared a.sample k f le mem) :
    Trace (command a k f le mem) h (xs ++ ys) t ↔
    ∃ s, Trace (command a k f le mem) h xs s ∧ Trace (command a k f le mem) s ys t :=
  TypedSpeciesComposition.append_iff (restores ready)

def WithFactories (direct : Bool) (p : TypedSpeciesDefault.Program) :=
  Complete p.source (fun k f le mem => ∃ t,
    Trace (command p.source k f le mem) initial p.steps t) direct

theorem with_factories_iff {direct : Bool} :
    WithFactories direct p ↔ TypedSpeciesDefault.Passed direct p := by
  apply complete_iff
  intro k f le mem ready
  exact ⟨fun ⟨s,x⟩ => ⟨s,(trace_iff ready).mp x⟩,fun ⟨s,x⟩ => ⟨s,(trace_iff ready).mpr x⟩⟩

def Passed := WithFactories false

theorem passed_iff : Passed p ↔ TypedSpeciesDefault.Passed false p := with_factories_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesDefault.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesDefault.Tokens}
    {p : TypedSpeciesDefault.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesDefault.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesDefaultComposition
