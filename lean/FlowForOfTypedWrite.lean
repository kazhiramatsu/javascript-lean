import FlowForOfTypedEngine
import FlowLinearGuard

/-!
A concrete write chooses the canonical encoded word, checks the index
and width, and writes all its bytes. Its projection also satisfies the
legacy relation for every admitted NaN payload. Arbitrary prior bytes,
including buffers other than the selected one, are threaded unchanged
outside the affected span.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfTypedComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf (Pull Scalar Exit Final)
open ForOf.Typed (Edit cell datum supported allowed)
open ForOfComposition (Actions Models)
variable {p : Program} {s t : World} {e : Option Edit} {r : Final World}
open ByteConversions (Field)
open ForOfComposition (execute execute_eq)
open Objects.DataViews (Bytes)
open Objects.TypedArrays (Fixed)
open TypedArrayConversion (element signature)
open ForOf.Typed (Writes Initialization Mirrors converted)
variable {a : Fixed} {le : Bool} {i x : Nat} {f : Field} {h k : Bytes} {xs : List Nat}

def write (a : Fixed) (f : Field) (le : Bool) (i x : Nat) : Code Bytes Unit :=
  require (i < a.count) <| require (f.format.width = a.kind.bytes) <|
  fetch (f.format.encode (converted f x)) fun w =>
    require (f.format.decode w.1 = .primitive (datum x)) <|
    .read fun h => .write ((a.span le i).write w.1 h) (.done ())

theorem write_iff :
    Trace (write a f le i x) h () k ↔ i < a.count ∧ f.format.width = a.kind.bytes ∧
    ∃ word nan, f.format.encode (converted f x) = some (word,nan) ∧
      f.format.decode word = .primitive (datum x) ∧ (a.span le i).write word h = k := by
  rw [Trace,Flow.VM.execution_iff,write,require_iff,require_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases f.format.encode (converted f x) with
  | none =>
    constructor
    · intro blocked;cases blocked
    · rintro ⟨_,_,bad,_⟩;cases bad
  | some pair =>
    obtain ⟨n,nan⟩ := pair
    rw [fetch,require_iff,Flow.Runs.read_iff,Flow.Runs.write_iff,
      Flow.Runs.done_iff,and_iff_right rfl]
    constructor
    · rintro ⟨ok,same⟩;exact ⟨n,nan,rfl,ok,same⟩
    · rintro ⟨_,_,eq,ok,same⟩;cases eq;exact ⟨ok,same⟩

theorem written (tr : Trace (write a f le i x) h () k) :
    Writes a f le i x h k := by
  obtain ⟨inside,width,w,nan,enc,dec,rfl⟩ := write_iff.mp tr
  obtain ⟨t,legal⟩ := a.setRead le width inside enc dec h
  obtain ⟨word,flag,same,_,all⟩ := legal.effect
  cases Option.some.inj (enc.symm.trans same)
  have fit : w < 256^(a.span le i).width := by
    change w < 256^a.kind.bytes
    rw [← width]
    exact (Objects.DataViews.Format.encoded enc).1
  have bytes := (a.span le i).stores w h
  exact ⟨width,inside,⟨w,nan,enc,bytes,all⟩,by
    rw [Fixed.get,ite_eq_left inside,bytes.recovered,Nat.mod_eq_of_lt fit,dec]⟩

theorem enabled (kind : a.kind = element f) (ok : supported f x = true)
    (inside : i < a.count) (le : Bool) (h : Bytes) :
    ∃ k, Trace (write a f le i x) h () k := by
  rw [supported,Bool.and_eq_true] at ok
  obtain ⟨n,input,w,nan,enc,dec⟩ := ByteConversions.row_iff.mp ok.2
  change some (Values.Number.ofNat x) = some n at input
  cases input
  exact ⟨_,write_iff.mpr ⟨inside,by rw [kind];exact (signature f).2.2.1,
    w,nan,enc,dec,rfl⟩⟩

def prepare (a : Fixed) (f : Field) (le : Bool) (i : Nat) : List Nat → Code Bytes Unit
  | [] => .done ()
  | v::vs => (write a f le i v).bind fun _ => prepare a f le (i+1) vs

theorem filled (tr : Trace (prepare a f le i xs) h () k) :
    Initialization a f le i xs h k := by
  induction xs generalizing h i with
  | nil => cases (done_iff.mp tr).2; exact .empty
  | cons y ys ih =>
    obtain ⟨_,head,tail⟩ := then_iff.mp tr
    exact .more (written head) (ih tail)

theorem fill (kind : a.kind = element f) (room : i + xs.length ≤ a.count)
    (all : xs.all (supported f) = true) (le : Bool) (h : Bytes) :
    ∃ ready, Trace (prepare a f le i xs) h () ready := by
  induction xs generalizing i h with
  | nil => exact ⟨h,done_iff.mpr ⟨rfl,rfl⟩⟩
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [List.length,Nat.add_comm ys.length 1,← Nat.add_assoc] at room
    have ok : i < a.count := Nat.le_trans (Nat.le_add_right _ _) room
    obtain ⟨t,head⟩ := enabled kind all.1 ok le h
    obtain ⟨k,tail⟩ := ih room all.2 t
    exact ⟨k,then_iff.mpr ⟨t,head,tail⟩⟩

end JsProof.Test262.ForOfTypedComposition
