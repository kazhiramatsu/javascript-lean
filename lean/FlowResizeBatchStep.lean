import FlowTypedRABCell
import Test262TypedRABBatch

/-! Use two reads before either write for a swap. In the clamped
case, feed the converter the represented number rather than
recovering an arbitrary natural from binary64. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open Objects.Assign (indexKey)

def stored (r : Region) (e : Element) (i : Nat) (v : V) : Code Memory Unit :=
  (ResizeAccess.put r (format e).big owner (indexKey i) v).bind fun out =>
    match out with
    | .normal () => .done ()
    | _ => .blocked "unsuccessful indexed assignment"

def adapt (e : Element) (v : V) : V :=
  if e = .clamped then
    match v with
    | .primitive (.number x) => ByteConversions.input .clamped x
    | _ => v
  else v

theorem adapt_scalar : adapt e (.primitive (scalar e x)) = conversion e x := by
  by_cases eq : e = .clamped
  · cases eq; rfl
  · unfold adapt conversion
    rw [ite_eq_right eq,ite_eq_right eq]

def issue (r : Region) (e : Element) : Update → Code Memory Unit
  | .put i x => stored r e i (conversion e x)
  | .swap i j =>
    (ResizeAccess.get r (format e).big owner (indexKey i)).bind fun left =>
    (ResizeAccess.get r (format e).big owner (indexKey j)).bind fun right =>
    (stored r e i (adapt e right)).bind fun _ => stored r e j (adapt e left)

def Performed (r : Region) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Update → Buffer → Block → Prop
  | .put i x,u,z => ResizeAccess.Written r s e le b i x u z
  | .swap i j,u,z => ∃ left right t d,
      ResizeAccess.ReadAt r s e le b i left ∧ ResizeAccess.ReadAt r s e le b j right ∧
      ResizeAccess.Written r s e le b i right t d ∧ ResizeAccess.Written r t e le d j left u z

theorem performed_iff :
    Performed r e le s b a t d ↔ TypedRABBatch.Performed r e le s b a t d := by
  constructor
  · intro ok
    cases a with
    | put => exact .put (ResizeAccess.written_iff.mp ok)
    | swap =>
      obtain ⟨_,_,_,_,l,r,x,y⟩ := ok
      exact .swap (ResizeAccess.read_at_iff.mp l) (ResizeAccess.read_at_iff.mp r)
        (ResizeAccess.written_iff.mp x) (ResizeAccess.written_iff.mp y)
  · intro ok
    cases ok with
    | put x => exact ResizeAccess.written_iff.mpr x
    | swap l r x y => exact ⟨_,_,_,_,ResizeAccess.read_at_iff.mpr l,ResizeAccess.read_at_iff.mpr r,
        ResizeAccess.written_iff.mpr x,ResizeAccess.written_iff.mpr y⟩

theorem stored_run (ok : ResizeAccess.Written r s e le b i x t d) :
    Runs machine (stored r e i (conversion e x)) (memory s) () (memory t) :=
  Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.2.1,.done⟩

theorem issued (ok : Performed r e le s b a t d) :
    Runs machine (issue r e a) (memory s) () (memory t) := by
  cases a with
  | put => exact stored_run ok
  | swap =>
    obtain ⟨_,_,_,_,l,k,x,y⟩ := ok
    refine Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp l.2,?_⟩
    refine Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp k.2,?_⟩
    rw [adapt_scalar,adapt_scalar]
    exact Runs.bind_iff.mpr ⟨_,_,stored_run x,stored_run y⟩

end JsProof.Test262.ResizeBatch
