import FlowAnnexCaptureCall

/-!
Calling a read reference and testing the return value are distinct.
For the continuation, check every return without recording additional
assertions in the source program's count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexCaptureComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open AnnexCapture (Frame)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict : Bool} {x y z : Frame} {n i : Nat}
  {p : AnnexCapture.Program} {h : Home} {b : Block}


open AnnexCapture (Called Repeat Live)

def applyRef (n : Nat) (op : Code Frame V) : Code Frame V := op.bind (call n)

theorem apply_iff {op : Code Frame V} {read : State → Option V}
    (ok : Reads op read) :
    Trace (applyRef n op) x v y ↔ ∃ q, read x.state = some q ∧ Called n q x v y := by
  rw [applyRef,bind_iff]
  constructor
  · rintro ⟨q,mid,act,run⟩
    obtain ⟨eq,rfl⟩ := ok .. |>.mp act
    exact ⟨q,eq,call_iff.mp run⟩
  · rintro ⟨q,eq,ran⟩
    exact ⟨q,x,(ok ..).mpr ⟨eq,rfl⟩,call_iff.mpr ran⟩

def inspect (op : Code Frame V) (expected : V) : Code Frame Unit :=
  op.bind fun actual => insist (Properties.same actual expected) (.done ())

theorem inspect_iff {op : Code Frame V} :
    Trace (inspect op v) x () y ↔ Trace op x v y := by
  rw [inspect,bind_iff]
  constructor
  · rintro ⟨a,t,ran,ok⟩
    rw [Trace,store_trace,store_test] at ok
    cases e : Properties.same a v with
    | false => rw [e] at ok;cases ok
    | true =>
      rw [e] at ok
      have eq : t = y := Option.some.inj ok
      cases eq
      cases (Properties.same_iff ..).mp e
      exact ran
  · intro ran
    refine ⟨v,y,ran,?_⟩
    rw [Trace,store_trace,store_test,(Properties.same_iff ..).mpr rfl];rfl

def replayCalls (h : Home) (n : Nat) (ret : V) : Nat → Code Frame Unit
  | 0 => .done ()
  | k+1 => (inspect (applyRef n (exported h)) ret).bind fun _ => replayCalls h n ret k

theorem calls_iff {k : Nat} :
    Trace (replayCalls h n r k) x () y ↔ Repeat h n r k x y := by
  induction k generalizing x with
  | zero =>
    rw [replayCalls,done_iff]
    exact ⟨fun ⟨_,eq⟩ => eq ▸ Repeat.nil,fun h => by cases h;exact ⟨rfl,rfl⟩⟩
  | succ k ih =>
    rw [replayCalls,then_iff]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨_,read,called⟩ := (apply_iff (exported_reads h)).mp (inspect_iff.mp one)
      exact .next read called (ih.mp tail)
    · intro old
      cases old with
      | next read called tail =>
        exact ⟨_,inspect_iff.mpr ((apply_iff (exported_reads h)).mpr ⟨_,read,called⟩),ih.mpr tail⟩

theorem calls_append {a b : Nat} : Trace (replayCalls h n r (a+b)) x () z ↔
    ∃ y, Trace (replayCalls h n r a) x () y ∧ Trace (replayCalls h n r b) y () z := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add,replayCalls]
    constructor
    · intro run
      exact ⟨_,done_iff.mpr ⟨rfl,rfl⟩,run⟩
    · rintro ⟨_,same,run⟩
      cases (done_iff.mp same).2
      exact run
  | succ a ih =>
    rw [Nat.succ_add,replayCalls,then_iff,replayCalls]
    constructor
    · rintro ⟨_,first,rest⟩
      obtain ⟨_,before,after⟩ := ih.mp rest
      exact ⟨_,then_iff.mpr ⟨_,first,before⟩,after⟩
    · rintro ⟨_,full,after⟩
      obtain ⟨_,first,before⟩ := then_iff.mp full
      exact ⟨_,first,ih.mpr ⟨_,before,after⟩⟩

end JsProof.Test262.AnnexCaptureComposition
