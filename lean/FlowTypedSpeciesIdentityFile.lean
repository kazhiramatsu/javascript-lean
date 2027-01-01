import FlowTypedSpeciesIdentitySlice
import FlowTypedSpeciesIdentityView
import FlowTypedSpeciesInstall
import FlowTypedSpeciesVisits

/-! A zero-length window with an existing species target leaves all
of the target's previous contents available for read-back. Every
factory also executes the initial constructor-registration steps. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesIdentityComposition
open TypedSpeciesIdentity
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (machine expansion effect require)
variable {w : Witness} {le : Bool} {s t : Bytes} {xs ys : Column}
open TypedSpeciesDefault (fresh)
open TypedSpeciesCount (blank)
open TypedFill (fill filled canonical transport Same)
variable {d : Destination} {k : Element} {mem post : Bytes}
open Objects.TypedArrays.Species (Arguments)
open TypedSpecies (Memory original resultId customId)
open TypedSpeciesRegionArgs (receiverId stored)
open TypedSpeciesComposition (Code allocate allocate_iff Loop idle)
open TypedSpeciesCountComposition (vm Action direct direct_iff)
open TypedArrayFamily (Factory)
variable {a : TypedSpecies.Input} {f : Factory} {args : Arguments} {extra : Bool}
  {h b : Memory} {u z : Loop}
open TypedSpeciesCountComposition (gather gather_iff)
open TypedSpeciesCount (Body map_length)
open TypedArrayIndex (Prepared)
variable {fn : Body} {isMap : Bool} {task : TypedSpeciesIdentity.Task}
variable {p : TypedSpeciesIdentity.Program} {prior : Column} {share : Bool}

def Tests (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (ys : Column) : TypedSpeciesIdentity.Task → Prop
  | .callback d isMap fn => ∃ last, Call (invoke a k f le mem d isMap fn ys) last
  | .window (.counted n) true => Shared a k f le mem n ys
  | .window (.counted n) false => ∃ last, Call (slice a k f le mem n ys) last
  | .window (.existing init) share =>
    ∃ last, Call (write a k f le mem (.existing init) false (emptyArgs share) [] ys) last

theorem untouched_iff :
    Tests a k f le mem ys (.window (.existing prior) share) ↔
    Executed a k f le mem (.window (.existing prior) share) ys := by
  constructor
  · rintro ⟨_,trace⟩
    exact .empty (write_iff.mp (Flow.VM.execution_iff.mp trace)).1
  · intro done
    cases done with
    | empty kept => exact ⟨_,Flow.VM.execution_iff.mpr (write_iff.mpr ⟨kept,rfl,rfl⟩)⟩

theorem tests_iff (ready : Prepared a.sample k f le mem) :
    Tests a k f le mem ys task ↔ Executed a k f le mem task ys := by
  cases task with
  | callback => exact invoke_iff ready
  | window dst mode =>
    cases dst with
    | existing => exact untouched_iff
    | counted => cases mode; exact slice_iff; exact shared_iff

def Passed (p : TypedSpeciesIdentity.Program) :=
  TypedSpeciesRegistration.Registered ∧
    TypedSpeciesComposition.Complete p.source (fun k f le mem =>
      TypedSpecies.Inherited (p.source.sample.request.layout k f) p.task.lookup ∧
      Tests p.source k f le mem p.expected p.task) false

theorem passed_iff : Passed p ↔ TypedSpeciesIdentity.Passed p :=
  and_congr TypedSpeciesRegistration.registered_iff
    (TypedSpeciesComposition.complete_iff fun _ _ _ _ ready => and_congr Iff.rfl (tests_iff ready))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSpeciesIdentity.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedSpeciesIdentity.Tokens}
    {p : TypedSpeciesIdentity.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedSpeciesIdentity.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedSpeciesIdentityComposition
