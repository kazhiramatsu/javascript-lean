import FlowTypedCallbackVisit

/-! The factory loop encloses the element loop, over all supported
mutable configurations. Each visit runs the ordered call program. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open Flow.Callback.Typed (walk Trace)
variable {p : TypedCallback.Program} {mode little half : Bool} {c : Call} {k : Element}
  {f : Factory} {mem : Objects.DataViews.Bytes} {out : Trail Log}
  {dest : TypedCallback.Target}
open TypedArrayFamily (Visits visits_iff)

inductive Factories (p : TypedCallback.Program) (mode half little : Bool) : List Factory → Prop where
  | nil : Factories p mode half little []
  | next {f : Factory} {fs : List Factory} :
      Visits (Visit p mode little f) (p.family.elements half) →
      Factories p mode half little fs → Factories p mode half little (f::fs)

theorem factories_iff {fs : List Factory} :
    Factories p mode half little fs ↔ TypedCallback.Factories p mode half little fs := by
  constructor
  · intro calls
    induction calls with
    | nil => exact .nil
    | next hit _ ih =>
      exact .next (visits_iff.mpr fun k hk => visit_iff.mp (visits_iff.mp hit k hk)) ih
  · intro calls
    induction calls with
    | nil => exact .nil
    | next hit _ ih =>
      exact .next (visits_iff.mpr fun k hk => visit_iff.mpr (visits_iff.mp hit k hk)) ih

structure Passed (p : TypedCallback.Program) (mode : Bool) : Prop where
  nonempty : p.calls ≠ []
  constructors : ∀ flags : Features, flags.immutable = false →
    ∀ half little, Factories p mode half little flags.factories

theorem passed_iff : Passed p mode ↔ TypedCallback.Passed p mode :=
  ⟨fun h => ⟨h.nonempty,fun flags off half little =>
      factories_iff.mp (h.constructors flags off half little)⟩,
    fun h => ⟨h.nonempty,fun flags off half little =>
      factories_iff.mpr (h.constructors flags off half little)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallback.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallback.Tokens} {p : TypedCallback.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallback.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackComposition
