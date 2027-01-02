import FlowForOfResizeEngine
import FlowTypedResizeBlock
import Test262ForOfResizeTrace

/-!
Read a complete element within the physical extent and validate its
Number projection. A request uses the shared concrete resize operation,
including preservation of old bytes and zero filling. Later iterations
receive the block produced by that operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)

def transfer (p : Scenario) (e : Element) (s : World) : Code Block Unit :=
  if due p s then
    (adjust 0 (p.after e) true).bind fun ok => insist ok (.done ())
  else .done ()

theorem transfer_iff :
    Trace (transfer p e s) b () k ↔ Effect p e s b k := by
  rw [transfer,Effect]
  cases due p s with
  | false =>
    exact done_iff.trans ((and_iff_right rfl).trans eq_comm)
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,bind_iff]
    constructor
    · rintro ⟨yes,mid,go,test⟩
      cases yes with
      | false => cases trace_iff.mp test
      | true =>
        cases (done_iff.mp test).2
        exact adjust_iff.mp go
    · intro ok
      exact ⟨true,k,adjust_iff.mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

def sample (p : Scenario) (e : Element) (le : Bool) (s : World) : Code Block Unit :=
  fetch (s.bound p e) fun len => require (s.index < len) <|
    .read fun b =>
      let i := p.offset+s.index
      require ((i+1)*e.bytes ≤ b.size) <|
        let value := (format e).decode (((array e).span le i).read b.data)
        require (value = .primitive (scalar e (s.current p))) <|
        require (observed value = some (.ofNat (s.current p))) (.done ())

theorem sample_iff :
    Trace (sample p e le s) b () k ↔
      ∃ len, s.bound p e = some len ∧ s.index < len ∧
        (p.offset+s.index+1)*e.bytes ≤ b.size ∧
        load e le (p.offset+s.index) b = .primitive (scalar e (s.current p)) ∧
        observed (load e le (p.offset+s.index) b) = some (.ofNat (s.current p)) ∧ b = k := by
  rw [Trace,Flow.VM.execution_iff,sample]
  cases s.bound p e with
  | none =>
    constructor
    · intro no;cases no
    · rintro ⟨_,bad,_⟩;cases bad
  | some len =>
    rw [fetch,require_iff,Flow.Runs.read_iff]
    dsimp only
    rw [require_iff,require_iff,require_iff,Flow.Runs.done_iff,and_iff_right rfl]
    constructor
    · intro ok; exact ⟨len,rfl,ok⟩
    · rintro ⟨_,eq,ok⟩;cases eq;exact ok

def rounds (p : Scenario) (e : Element) (le : Bool) : Nat → World → Code Block World
  | 0,s => .done s
  | n+1,s => (sample p e le s).bind fun _ =>
      (transfer p e s).bind fun _ => rounds p e le n (s.next p e (s.current p))

theorem rounds_iff :
    Trace (rounds p e le n s) b t k ↔ Visits p e le n s b t k := by
  induction n generalizing b s with
  | zero =>
    rw [rounds,done_iff]
    constructor
    · rintro ⟨rfl,rfl⟩;exact .empty
    · intro h;cases h;exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds,then_iff]
    constructor
    · rintro ⟨_,first,next⟩
      obtain ⟨len,bound,inside,bytes,get,number,rfl⟩ := sample_iff.mp first
      obtain ⟨_,changed,rest⟩ := then_iff.mp next
      exact .step bound inside bytes get number (transfer_iff.mp changed) (ih.mp rest)
    · intro h
      cases h with
      | step bound inside bytes get number changed rest =>
        exact ⟨b,sample_iff.mpr ⟨_,bound,inside,bytes,get,number,rfl⟩,
          then_iff.mpr ⟨_,transfer_iff.mpr changed,ih.mpr rest⟩⟩

end JsProof.Test262.ForOfResizeComposition
