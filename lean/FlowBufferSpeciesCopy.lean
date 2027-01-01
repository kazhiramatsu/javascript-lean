import FlowBufferSpeciesAllocate
import FlowLinearComponent

/-!
The existing invocation relation describes a byte-copy decision,
a constructor and a final object store. A separate byte projection
performs that exact copy, retaining all bytes on rejection. For
arbitrary memory the frame property concerns this copy operation.
Concrete fresh data blocks in this profile start with zero bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSpeciesComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSpecies
open DataViewFlow (Trace)
variable {p : BufferSpecies.Program} {h t u : Slice.Store} {k : Place} {v : Objects.Value}
  {s strict : Bool} {length : Nat} {w : Window} {body : Body} {result : Slice.Result}
  {xs ys : List Action} {log : List Slice.Result}


def invokePlan (s : Bool) (length : Nat) (w : Window) (body : Body) : Code Store Slice.Result :=
  select.bind fun
    | .typeError => .done .selectionError
    | .throwValue _ => .blocked "unsupported selection exception"
    | .normal c =>
      (build s length w.count body c).bind fun b =>
        (validate s w (source s length) b).bind fun verdict =>
          .done (.constructed c b verdict)

theorem invoke_eq (s : Bool) (length : Nat) (w : Window) (body : Body) (h : Store) :
    effect (invokePlan s length w body) h = invoke s length w body h := by
  rw [invokePlan,Flow.Linear.sequence,select_eq,invoke]
  cases SpeciesConstructor.run ops h 0 with
  | none => rfl
  | some pair =>
    obtain ⟨reply,t⟩ := pair
    cases reply with
    | typeError | throwValue => rfl
    | normal c =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,build_eq]
      cases construct s length w.count body t c with
      | none => rfl
      | some pair =>
        obtain ⟨b,u⟩ := pair
        dsimp only [Bind.bind,Option.bind]
        rw [Flow.Linear.sequence,validated]
        rfl

theorem invoked :
    Trace (invokePlan s length w body) h result t ↔ Invoked s length w body h (result,t) := by
  rw [Trace,trace_iff,invoke_eq,invoke_iff]

abbrev Bytes := DataViews.Bytes
abbrev Memory := Store × Bytes

def objects : Projection Store Memory :=
  projection Prod.fst (fun h t => (t,h.2)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def commit (w : Window) (data : Bytes) : Slice.Result → Bytes
  | .constructed _ b (.ready n) => copy 0 b.data w.first n data
  | _ => data

def transfer (s : Bool) (length : Nat) (w : Window) (body : Body) : Code Memory Slice.Result :=
  (objects.lift id (invokePlan s length w body)).bind fun r =>
    .read fun h => .write (h.1,commit w h.2 r) (.done r)

variable {bytes after : Bytes}

theorem transfer_iff : Trace (transfer s length w body) (h,bytes) result (t,after) ↔
    Invoked s length w body h (result,t) ∧ after = commit w bytes result := by
  rw [Trace,Flow.VM.execution_iff,transfer,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,⟨u,d⟩,left,right⟩
    obtain ⟨first,eq⟩ := (lift_iff objects).mp left
    have unchanged : bytes = d := congrArg Prod.snd eq
    subst d
    cases right with
    | read more =>
      cases more with
      | write done =>
        cases done
        exact ⟨invoked.mp (Flow.VM.execution_iff.mpr first),rfl⟩
  · rintro ⟨ran,rfl⟩
    exact ⟨_,(t,bytes),(lift_iff objects).mpr ⟨Flow.VM.execution_iff.mp (invoked.mpr ran),rfl⟩,
      .read (.write .done)⟩

theorem copied {ctor n : Nat} {b : Block}
    (done : Trace (transfer s length w body) (h,bytes) (.constructed ctor b (.ready n)) (t,after)) :
    Copied 0 b.data w.first n bytes after := by
  obtain ⟨ok,rfl⟩ := transfer_iff.mp done
  exact copied_invocation ok bytes

end JsProof.Test262.BufferSpeciesComposition
