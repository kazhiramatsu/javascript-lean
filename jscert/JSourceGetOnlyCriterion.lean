import JSourceGetOnlyRequired

/-! Exact domain of default [[Get]] on a modeled null-ended heap
    with a string payload, for keys without a table accessor. The
    signed-conversion gap disappears if a table entry takes priority. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

def UniqueGet.DataAt (o : Object) (word : Text) :=
  ∀ desc, o.own (.string word) = some desc → ∃ v, UniqueGet.Yields (some desc) v

theorem UniqueGet.scalar (size : str.length ≤ Arrays.maxLength)
    (data : UniqueGet.DataAt o word) (hit : UniqueGet.answerAt o str word = some d) :
    ∃ v, UniqueGet.Yields d v := by
  unfold UniqueGet.answerAt at hit
  cases seen : o.own (.string word) with
  | some desc =>
    rw [seen] at hit
    cases Option.some.inj hit
    exact data _ seen
  | none =>
    rw [seen] at hit
    change IndexReport.answer str word = some d at hit
    rw [IndexReport.answer] at hit
    split at hit
    · cases hit; exact ⟨_,.none⟩
    split at hit
    · cases hit
    have key := Option.some.inj hit
    cases d with
    | none => exact ⟨_,.none⟩
    | some desc =>
      obtain ⟨_,_,_,rfl⟩ := (StringIndex.property_iff size).mp key
      exact ⟨_,.data⟩

theorem UniqueGet.criterion (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (name : key.val = units word) (valid : Text.Valid word)
    (last : o.prototype = none) (data : UniqueGet.DataAt o word) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      ∃ d v, UniqueGet.answerAt o str word = some d ∧ UniqueGet.Yields d v ∧
        out.val = normalOut st.val (.val v) := by
  constructor
  · intro run
    obtain ⟨_,hit⟩ := UniqueGet.required layout name valid run
    obtain ⟨_,yields⟩ := UniqueGet.scalar layout.bound data hit
    have exactRead := UniqueGet.read layout valid (fun _ => last) hit yields cfg cx
    exact ⟨_,_,hit,yields,(exactRead.iff name).mp run⟩
  rintro ⟨_,_,hit,yields,eq⟩
  exact ((UniqueGet.read layout valid (fun _ => last) hit yields cfg cx).iff name).mpr eq

theorem UniqueGet.exists_iff (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (name : key.val = units word) (valid : Text.Valid word)
    (last : o.prototype = none) (data : UniqueGet.DataAt o word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ out : E .t_out, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) ↔
      (o.own (.string word) = none → word ≠ Restore.decimalUnits) := by
  constructor
  · rintro ⟨out,run⟩ miss eq
    obtain ⟨d,hit⟩ := UniqueGet.required layout name valid run
    rw [UniqueGet.answerAt,miss] at hit
    cases ((IndexReport.excluded _ _).mpr eq).symm.trans hit
  intro allowed
  obtain ⟨d,hit⟩ : ∃ d, UniqueGet.answerAt o str word = some d := by
    cases got : UniqueGet.answerAt o str word with
    | some d => exact ⟨d,rfl⟩
    | none =>
      rw [UniqueGet.answerAt] at got
      cases miss : o.own (.string word) with
      | some => rw [miss] at got; cases got
      | none =>
        rw [miss] at got
        exact False.elim (allowed miss ((IndexReport.excluded _ _).mp got))
  obtain ⟨_,yields⟩ := UniqueGet.scalar layout.bound data hit
  obtain ⟨k,_,result,raw,_,_,proof,_⟩ :=
    (UniqueGet.read layout valid (fun _ => last) hit yields cfg cx).witness
  have eq : k = key := Subtype.ext (raw.trans name.symm)
  subst k
  exact ⟨result,proof.execution⟩

/-- The spelling of 2^31 prevents even taking the first
    prototype step. The object may have a real non-null parent. -/
theorem UniqueGet.blocked (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (name : key.val = units Restore.decimalUnits)
    (miss : o.own (.string Restore.decimalUnits) = none) :
    ¬ Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) := by
  intro run
  obtain ⟨d,hit⟩ := UniqueGet.required layout name (NumberInput.valid 2147483648) run
  rw [UniqueGet.answerAt,miss] at hit
  cases ((IndexReport.excluded str Restore.decimalUnits).mpr rfl).symm.trans hit

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.scalar
#print axioms JsProof.JSCert.Source.UniqueGet.criterion
#print axioms JsProof.JSCert.Source.UniqueGet.exists_iff
#print axioms JsProof.JSCert.Source.UniqueGet.blocked
