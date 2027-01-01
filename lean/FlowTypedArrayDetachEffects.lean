import FlowTypedArrayDetachSpecies

/-!
Compose observable effects on the argument flags. The two conversion
steps alone set both flags. Selection and failed construction are still
required for a successful trace of a subarray assertion.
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


def effects (fb : Calls Unit) (l : Layout) := Flow.Series.compile (event fb l)

variable {xs ys : List Action} {s t : Marks}

theorem effects_append :
    Trace (effects fb l (xs ++ ys)) s () t ↔
      ∃ mid, Trace (effects fb l xs) s () mid ∧ Trace (effects fb l ys) mid () t :=
  Flow.Series.trace_append

theorem converted {x y : Nat} :
    Trace (effects fb l [.convert firstId x,.convert secondId y]) (false,false) () (true,true) :=
  trace_iff.mpr rfl

theorem after_conversion (align : l.offset % l.kind.bytes = 0) :
    Trace (effects fb l [.select (address .constructor l.kind),.construct bufferId l.offset 0])
      s () s := by
  rw [Trace,trace_iff,effects,Flow.Series.compile,Flow.Linear.sequence,selected]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Series.compile,Flow.Linear.sequence,constructed fb align]
  rfl

theorem exact_flags (fb : Calls Unit) (align : l.offset % l.kind.bytes = 0) (why : Reason) :
    Trace (effects fb l (why.effects l)) (false,false) () (flags l why) := by
  cases why with
  | species x y =>
    rw [flags,Reason.effects,conversions]
    exact (effects_append (xs:=[.convert firstId x,.convert secondId y])
      (ys:=[.select (address .constructor l.kind),.construct bufferId l.offset 0])).mpr
        ⟨(true,true),converted,after_conversion align⟩
  | _ => exact Flow.VM.execution_iff.mpr .done

theorem effects_iff (align : l.offset % l.kind.bytes = 0) :
    Trace (effects fb l (why.effects l)) (false,false) () t ↔ flags l why = t := by
  have ok := exact_flags fb align why
  exact ⟨fun run => congrArg Prod.snd (Option.some.inj
    ((trace_iff.mp ok).symm.trans (trace_iff.mp run))),fun eq => eq ▸ ok⟩

end JsProof.Test262.TypedArrayDetachComposition
