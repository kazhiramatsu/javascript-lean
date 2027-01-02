import FlowTypedViewLengthBody
import FlowTypedOwnDirect

/-! Read the actual resize function through the global prototype chain,
then execute the constructor roster for every admissible schedule.
Individual callbacks retain the stronger safety policy. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open IteratorAttempt (world resizeType ReadAt)
open GeneratorMeta (key ascii)
open TypedArrayFamily (Visits visits_iff)
open TypedArrayVisits (visit visit_iff)
open TypedGetterComposition (Metadata width_iff)

def Read (i : Nat) (name : String) (v : Objects.Value) :=
  ∀ call, TypedIntrinsic.Read call world.heap i (key name) world.heap.nodes.length
    (.normal v) world.heap

theorem read_iff {i : Nat} {name : String} {value : Objects.Value} :
    Read i name value ↔ ReadAt i name value :=
  forall_congr' fun _ => TypedIntrinsic.trace_iff

def ExistsResize :=
  Read 2 "ArrayBuffer" (.object 3) ∧ Read 3 "prototype" (.object 4) ∧
  Read 4 "resize" (.object 5) ∧ (world.role 5).callable = true ∧
  resizeType = some (ascii "function")

theorem resize_iff : ExistsResize ↔ IteratorAttempt.Installed := by
  rw [ExistsResize,read_iff,read_iff,read_iff]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun old => ⟨old.ctor,old.proto,old.resize,old.callable,old.type⟩⟩

def Checked (p : TypedViewLength.Program) :=
  ExistsResize ∧ (p.ready = true ∧ attempts p.instructions ≤ 8) ∧
  (∀ flags : TypedArrayFamily.Features, flags.direct = [.passthrough]) ∧
  ∀ half, let kinds := p.family.elements half
          (∀ e ∈ kinds, Metadata e "BYTES_PER_ELEMENT" (TypedArrayBrands.number e.bytes)) ∧
          ∀ (call : Objects.Calls Unit) (schedule : List Bool),
            schedule.length = attempts p.instructions →
              Trace (visit (execute p call schedule) kinds) () kinds ()

theorem checked_iff : Checked p ↔ Passed p := by
  constructor
  · rintro ⟨installed,ready,flags,rows⟩
    refine ⟨resize_iff.mp installed,ready,fun features half =>
      ⟨flags features,visits_iff.mpr ?_⟩⟩
    intro kind mem
    exact all_iff.mp fun call bits len => (visit_iff.mp ((rows half).2 call bits len)).2 kind mem
  · intro old
    refine ⟨resize_iff.mpr old.resize,old.ready,fun flags => (old.helper flags false).1,
      fun half => ⟨fun kind _ => width_iff.mpr (TypedGetter.width kind),?_⟩⟩
    intro call bits len
    refine visit_iff.mpr ⟨rfl,fun kind mem => ?_⟩
    exact all_iff.mpr (visits_iff.mp (old.helper ⟨true,true,false⟩ half).2 kind mem) call bits len

theorem unique_schedule (ok : Checked p) (member : p.family.contains e = true)
    (length : bits.length = attempts p.instructions) (call : Objects.Calls Unit) :
    ∃ t v, Run (p.layout e) true call p.instructions (p.fresh e,none,bits) (t,v,[]) ∧
      ∀ next policy u w, Run (p.layout e) policy next p.instructions
        (p.fresh e,none,bits) (u,w,[]) → t = u ∧ v = w := by
  have mem := (p.family.admitted e true).mpr ⟨member,.inl rfl⟩
  have body := (visit_iff.mp ((ok.2.2.2 true).2 call bits length)).2 e mem
  obtain ⟨_,t,v,run⟩ := executed.mp body
  exact ⟨t,v,run,fun _ _ _ _ other => (projects run).unique (projects other)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedViewLength.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedViewLength.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedViewLengthComposition
