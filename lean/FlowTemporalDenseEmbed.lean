import FlowTemporalDenseSteps
import FlowTemporalLookup

/-!
Lift a heap action through a calendar store. The store is unchanged
and a read runs against the world at that instruction, including all
earlier writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

def embed : TemporalWorld.Code S α → Flow.Plan (State S) Empty Unit α
  | .done v => .done v
  | .blocked msg => .blocked msg
  | .read next => .read fun s => embed (next s.1)
  | .write w next => .read fun s => .write (w,s.2) (embed next)
  | .request q _ => nomatch q

theorem embed_iff {c : TemporalWorld.Code S α} {answer : α} :
    Runs (Flow.plain expansion) (embed c) (w,a) answer (t,b) ↔
    Runs TemporalWorld.system c w answer t ∧ b = a := by
  induction c generalizing w a with
  | done x =>
    rw [embed,Runs.done_iff,Runs.done_iff]
    constructor
    · rintro ⟨rfl,h⟩; cases h; exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl⟩
  | blocked =>
    rw [embed]
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | read f ih =>
    rw [embed,Runs.read_iff,Runs.read_iff]
    exact ih w
  | write u next ih =>
    rw [embed,Runs.read_iff,Runs.write_iff,Runs.write_iff]
    exact ih
  | request => contradiction

def expect (c : TemporalWorld.Code S α) (answer : α) : Program S :=
  ⟨Unit,fun _ => (embed c).bind fun got => .done (got = answer)⟩

theorem expect_iff {c : TemporalWorld.Code S α} {answer : α} :
    Pass (expect c answer) w a t b ↔ Runs TemporalWorld.system c w answer t ∧ b = a := by
  constructor
  · intro ok
    obtain ⟨_,q,ran,valid⟩ := pass_iff.mp ok
    obtain ⟨got,⟨u,l⟩,first,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,same⟩ := Runs.done_iff.mp last
    cases same
    cases valid
    exact embed_iff.mp first
  · intro ok
    exact pass_iff.mpr ⟨(),answer = answer,
      Runs.bind_iff.mpr ⟨answer,(t,b),embed_iff.mpr ok,.done⟩,rfl⟩

def probe (i : ObjectId) (k : Key) (v : V) (next : Program S) : Program S :=
  seq (expect (TemporalWorld.checkAt 2 i k v) ()) next

theorem probe_iff {k : Key} {next : Program S} :
    Pass (probe i k v next) w a t b ↔
    TemporalWorld.ReadsAt 2 w i k v ∧ Pass next w a t b := by
  rw [probe,seq_iff]
  constructor
  · rintro ⟨m,l,ran,rest⟩
    obtain ⟨first,rfl⟩ := expect_iff.mp ran
    obtain ⟨read,rfl⟩ := TemporalWorld.checkAt_iff.mp first
    exact ⟨read,rest⟩
  · rintro ⟨read,rest⟩
    exact ⟨w,a,expect_iff.mpr ⟨TemporalWorld.checkAt_iff.mpr ⟨read,rfl⟩,rfl⟩,rest⟩

end JsProof.Test262.TemporalDense
