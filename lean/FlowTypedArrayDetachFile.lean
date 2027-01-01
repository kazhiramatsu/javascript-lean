import FlowTypedArrayDetachStep
import FlowTypedArrayVisitsTable

/-!
The cut is witnessed by the same lexer and parser. Every available
factory and constructor is visited, in order, for either float16 setting.
Neither property lookup nor species selection assumes a fallback getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayDetachComposition
open Objects TypedArrays Flow.Linear TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayDetach
open TypedArrayInstances (Getter)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (build build_iff followed required detachView release)
variable {l : Layout} {name : String} {args : Arguments} {why : Reason}
  {fb : Calls Unit} {route : Route} {probe : TypedArrayDetach.Probe}
  {e : Element} {f : Factory} {pr : TypedArrayDetach.Program} {strict : Bool}


open TypedArrayVisits (Report table expected)
open TypedArraySetup (factories)

def program (fb : Calls Unit) (pr : TypedArrayDetach.Program)
    (flags : Features) (half : Bool) :=
  table (callback fb pr) (pr.family.elements half) (factories pr.request.selection flags)

theorem script_iff {flags : Features} {half : Bool} {log : Report} :
    Trace (program fb pr flags half) () log () ↔
      log = expected (pr.family.elements half) (factories pr.request.selection flags) ∧
        Loops pr (pr.family.elements half) (factories pr.request.selection flags) := by
  rw [program,loops_iff]
  exact TypedArrayVisits.table_iff (fun _ _ => iteration_iff)

def File (pr : TypedArrayDetach.Program) : Prop :=
  ∀ (flags : Features) (half : Bool) (fb : Calls Unit),
    Trace (program fb pr flags half) ()
      (expected (pr.family.elements half) (factories pr.request.selection flags)) ()

theorem file_iff : File pr ↔ Verified pr :=
  ⟨fun run flags half => ⟨TypedArraySetup.nonempty _ _,pr.family.nonempty _,
    (script_iff.mp (run flags half fun _ _ _ h => (.typeError,h))).2⟩,
    fun ok flags half _ => script_iff.mpr ⟨rfl,(ok flags half).2.2⟩⟩

theorem check_iff : check pr = true ↔ File pr := verified_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    TypedArrayDetach.parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedArrayDetach.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayDetach.Program} (bind : src = header ++ body)
    (comment : headerOK header = true) (tokens : DataViewScan.lexCut a b body = .ok ts)
    (parsed : TypedArrayDetach.parse ts = some program) (ok : check program = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TypedArrayDetachComposition
