import JModelJSONCall
import Test262JSONControlLoop

/-!
Array enumeration keeps the original dense writes and visited keys.
Each selected code-unit vector is assembled in a separate reader job
and must give syntaxError. This is independent of grammar fuel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONControlFile
open Test262 JSONControlLoop Values Objects
open AsyncMachine (Ends)
open IsolatedRead
open Arrays.DenseForIn

def piece (input : Text) : Piece → Text
  | .literal x => x
  | .item => input

def join (input : Text) : List Piece → Job Text
  | [] => .done []
  | x::xs => (join input xs).bind fun tail => .done (piece input x ++ tail)

theorem joined (input : Text) (pieces : List Piece) :
    extract (join input pieces) = some (assemble input pieces) := by
  induction pieces with
  | nil => rfl
  | cons p xs ih => rw [join,link,ih]; cases p <;> rfl

def Rejects (parts : List Piece) (input : Text) :=
  ∃ text, Ends (join input parts) () text () ∧ text.length ≤ 9007199254740991 ∧
    (¬ JSONShift.Validated text) ∧
    JSONCall.Call none (.scalar (.plain (.text text))) .syntaxError

theorem rejects {parts input} : Rejects parts input ↔ JSONControlLoop.Rejected parts input := by
  constructor
  · rintro ⟨text,make,small,no,ran⟩
    rw [trace,joined] at make
    cases make
    exact ⟨small,fun h => no (JSONShift.validated.mpr h),JSONCall.call.mp ran⟩
  · rintro ⟨small,no,ran⟩
    exact ⟨_,trace.mpr (joined _ _),small,fun h => no (JSONShift.validated.mp h),
      JSONCall.call.mpr ran⟩

def Visit (parts : List Piece) (v : Objects.Value) :=
  ∃ input, v = .primitive (.text input) ∧ Rejects parts input

theorem visit {parts v} : Visit parts v ↔ safe parts v :=
  exists_congr fun _ => and_congr .rfl rejects

theorem walk {parts vs} : Executed (Visit parts) vs ↔ Executed (safe parts) vs := by
  constructor
  · rintro ⟨a,o,ks,b,c,d,e,f,g⟩
    refine ⟨a,o,ks,b,c,d,e,f,?_⟩
    intro k mem
    obtain ⟨v,h,w⟩ := g k mem
    exact ⟨v,h,visit.mp w⟩
  · rintro ⟨a,o,ks,b,c,d,e,f,g⟩
    refine ⟨a,o,ks,b,c,d,e,f,?_⟩
    intro k mem
    obtain ⟨v,h,w⟩ := g k mem
    exact ⟨v,h,visit.mpr w⟩

def Evidence (p : JSONControlLoop.Program) : Prop :=
  configured p = true ∧ (∀ x ∈ p.inputs, Rejects p.pieces x) ∧
  Executed (Visit p.pieces) (cells p.inputs)

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  and_congr .rfl (and_congr (forall_congr' fun _ => forall_congr' fun _ => rejects) walk)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONControlLoop.Pass strict src ↔ Accepted sys s JSONControlLoop.lexAll JSONControlLoop.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONControlFile
