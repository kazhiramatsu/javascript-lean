import FlowTypedCtorProtoObserve
import FlowTypedArrayVisits
import Test262TypedCtorRealm

/-! A single new target is installed before the roster. Each trial uses
a local heap projection with that target. Host access is gated by the
target parsed from the exact Script. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProtoComposition
open TypedCtorProto
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Construction (Argument Geometry layout initialized_iff)
open Objects.ConstructorRealm (protoKey)
open Objects.SpeciesConstructor (ctorKey)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
variable {e : Element} {t : Target} {proto : Proto} {a : TypedCtorProto.Input}
  {result : Expected} {p : TypedCtorProto.Program} {withRealm : Bool}
open TypedArrayFamily (Features)
open TypedArrayVisits (visit visits)

def sample (p : TypedCtorProto.Program) (e : Element) : Code Unit Unit :=
  (prepare e p.arg).bind fun _ => invoke p.target e p.arg p.expected

theorem sample_iff : Trace (sample p e) () () () ↔ Visit p e := by
  rw [sample,followed,prepare_iff]
  exact ⟨fun ⟨args,ran⟩ => ⟨ready e,args,(invoke_iff args).mp ran⟩,
    fun site => ⟨site.input,(invoke_iff site.input).mpr site.reached⟩⟩

def driver (withRealm : Bool) (p : TypedCtorProto.Program) (half : Bool) :
    Code World (List Element) :=
  require ((p.target == .remote) = withRealm) <|
    (install p.target).bind fun _ =>
    .read fun targetHeap =>
      require (targetHeap = p.target.world) <|
        (isolate () (visit (sample p) (p.family.elements half))).bind fun log => .done log.1

theorem driver_iff {half : Bool} {log : List Element} :
    Trace (driver withRealm p half) p.target.before log p.target.world ↔
      (p.target == .remote) = withRealm ∧ p.target.Setup ∧
      log = p.family.elements half ∧ TypedArrayFamily.Visits (Visit p) (p.family.elements half) := by
  rw [driver,Trace,Flow.VM.execution_iff,Flow.Linear.require_iff,Runs.bind_iff]
  have check := @visits (cb := sample p) (kinds := p.family.elements half)
    (log := log) (success := Visit p) (fun _ => sample_iff)
  constructor
  · rintro ⟨host,⟨⟩,_,placed,tail⟩
    obtain ⟨eq,next⟩ := Flow.Linear.require_iff.mp (Runs.read_iff.mp tail)
    cases eq
    obtain ⟨⟨_,⟨⟩⟩,_,all,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨host,install_iff.mp (Flow.VM.execution_iff.mpr placed),
      check.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp all).1)⟩
  · rintro ⟨host,placed,all⟩
    exact ⟨host,(),_,Flow.VM.execution_iff.mp (install_iff.mpr placed),
      .read (Flow.Linear.require_iff.mpr ⟨rfl,Runs.bind_iff.mpr ⟨(log,()),_,
        isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (check.mpr all),rfl⟩,.done⟩⟩)⟩

def Checked (withRealm : Bool) (p : TypedCtorProto.Program) :=
  ∀ half, Trace (driver withRealm p half) p.target.before (p.family.elements half) p.target.world

theorem checked_iff : Checked withRealm p ↔ Passed withRealm p := by
  constructor
  · intro all
    have first := driver_iff.mp (all true)
    exact ⟨first.1,first.2.1,fun flags half =>
      ⟨flags.only_passthrough,(driver_iff.mp (all half)).2.2.2⟩⟩
  · intro checked half
    exact driver_iff.mpr ⟨checked.host,checked.setup,rfl,(checked.helper ⟨true,true,false⟩ half).2⟩

def PassWith (withRealm strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked withRealm p

def Pass := PassWith false

theorem passWith_iff {strict : Bool} {effective : String} :
    PassWith withRealm strict effective ↔ TypedCtorProto.PassWith withRealm strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCtorProto.Pass strict effective := passWith_iff

theorem realm_iff {strict : Bool} {effective : String} :
    PassWith true strict effective ↔ TypedCtorRealm.Pass strict effective := passWith_iff

theorem both {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withRealm p = true) (mode : Bool) :
    PassWith withRealm mode (script mode src) :=
  passWith_iff.mpr (TypedCtorProto.both bind comment lex read checked mode)

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode

theorem realmBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : TypedCtorRealm.verify p = true) (mode : Bool) :
    PassWith true mode (script mode src) :=
  both bind comment lex read checked mode

end JsProof.Test262.TypedCtorProtoComposition
