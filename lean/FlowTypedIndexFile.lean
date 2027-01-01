import FlowTypedIndexSetup
import FlowTypedCallbackInit
import Test262TypedArrayIndex

/-! Each canonical numeric query runs on exactly the initialized
snapshot. Prototype setup and the host detach requirement are retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexComposition
open TypedArrayIndex
open Objects (Descriptor Key Heap Object)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect sequence expansion fetch)
open Flow.Linear.Query (eval)
open TypedArrayFamily (Features Factory Visits visits_iff)
variable {a : Snapshot} {key : Key} {d : Option Descriptor} {q : Query}
variable {p : TypedArrayIndex.Program} {le : Bool} {f : Factory} {k : Element}

def Trace (a : Snapshot) (qs : List Query) :=
  Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile (query a) qs) ())
    (Flow.VM.start (.done ()) ())

theorem trace_iff {qs : List Query} : Trace a qs ↔ Observed a qs := by
  rw [Trace,Flow.VM.execution_iff]
  induction qs with
  | nil => exact ⟨fun _ => .nil,fun _ => .done⟩
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨⟨⟩,ran,more⟩
      exact .next (query_iff.mp (Flow.Linear.Query.trace.mp (Flow.VM.execution_iff.mpr ran)))
        (ih.mp more)
    · intro done
      cases done with
      | next got later => exact ⟨(),Flow.VM.execution_iff.mp
          (Flow.Linear.Query.trace.mpr (query_iff.mpr got)),ih.mpr later⟩

theorem append_iff {xs ys : List Query} : Trace a (xs ++ ys) ↔ Trace a xs ∧ Trace a ys := by
  rw [Trace,Flow.Series.trace_append]
  exact ⟨fun ⟨⟨⟩,one,two⟩ => ⟨one,two⟩,fun ⟨one,two⟩ => ⟨(),one,two⟩⟩

def Iteration (p : TypedArrayIndex.Program) (little : Bool) (f : Factory) (kind : Element) :=
  ∃ mem, TypedFill.Initialized p.sample kind f little mem ∧
    Trace (p.sample.snapshot kind f little mem) p.queries

theorem iteration_iff : Iteration p le f k ↔ TypedArrayIndex.Iteration p le f k :=
  ⟨fun ⟨mem,ready,run⟩ => ⟨mem,TypedFill.initialized_iff.mp ready,trace_iff.mp run⟩,
   fun ⟨mem,ready,run⟩ => ⟨mem,TypedFill.initialized_iff.mpr ready,trace_iff.mpr run⟩⟩

structure Verified (p : TypedArrayIndex.Program) : Prop where
  prototype : ∃ o, Flow.VM.Trace expansion
    (Flow.VM.start (Flow.Series.compile install p.prototype) {}) (Flow.VM.start (.done ()) o)
  contents : p.sample.check = true
  runs : ∀ flags half little, ∀ f ∈ p.sample.options flags,
    Visits (Iteration p little f) (p.sample.family.elements half)

theorem verified_iff : Verified p ↔ TypedArrayIndex.Verified p :=
  ⟨fun ⟨⟨o,init⟩,ok,runs⟩ => ⟨⟨o,install_iff.mp init⟩,ok,fun flags half little f selected =>
      visits_iff.mpr fun k hit => iteration_iff.mp (visits_iff.mp (runs flags half little f selected) k hit)⟩,
    fun ⟨⟨o,init⟩,ok,runs⟩ => ⟨⟨o,install_iff.mpr init⟩,ok,fun flags half little f selected =>
      visits_iff.mpr fun k hit => iteration_iff.mpr (visits_iff.mp (runs flags half little f selected) k hit)⟩⟩

def Pass (detach : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.detach = detach ∧ Verified p

theorem pass_iff {detach strict : Bool} {effective : String} :
    Pass detach strict effective ↔ TypedArrayIndex.Pass detach strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayIndex.Program} {detach : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = detach) (ok : check program = true)
    (strict : Bool) : Pass detach strict (script strict src) :=
  pass_iff.mpr (TypedArrayIndex.pass_cut bind comment tokens parsed uses ok strict)

end JsProof.Test262.TypedArrayIndexComposition
