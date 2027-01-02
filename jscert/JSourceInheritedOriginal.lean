import JSourceInheritedLookup

/-! The pinned signed-index semantics, with the actual prototype walk.
      Failure to derive a result is distinct from returning undefined. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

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

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

def Inherited.legacy (o : Object) (str word : Text) : Option Objects.Value :=
  (UniqueGet.answerAt o str word).bind fun d => StringGet.pick (Inherited.lookup word d)

theorem Inherited.original (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (name : key.val = units word)
    (seen : UniqueGet.answerAt o str word = some d)
    (yields : UniqueGet.Yields (Inherited.lookup word d) v) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut st.val (.val v) :=
  (Inherited.heap_path heap seen).iff valid name
    (by rw [heap.layout.ready.found];rfl) yields

theorem Inherited.legacy_iff (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (name : key.val = units word) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      (Inherited.legacy o str word).map (StringGet.done st) = some out := by
  rw [Inherited.legacy]
  cases seen : UniqueGet.answerAt o str word with
  | none =>
    constructor
    · intro ran
      obtain ⟨_,got⟩ := UniqueGet.required heap.layout name valid ran
      cases seen.symm.trans got
    · intro absent;cases absent
  | some d =>
    obtain ⟨v,yields⟩ := Inherited.select heap seen
    rw [Inherited.original heap valid name seen yields, Option.bind_some,
      StringGet.pick_iff.mpr yields, Option.map_some, Option.some.injEq,
      ← StringGet.completed heap]
    exact ⟨fun eq => (Subtype.ext eq).symm,fun eq => eq ▸ rfl⟩

theorem Inherited.exists_iff (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (name : key.val = units word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ out : E .t_out, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out)) ↔
      (o.own (.string word) = none → word ≠ Restore.decimalUnits) := by
  constructor
  · rintro ⟨out,run⟩ miss eq
    subst word
    exact UniqueGet.blocked heap.layout name miss run
  intro allowed
  cases seen : UniqueGet.answerAt o str word with
  | some d =>
    obtain ⟨v,yields⟩ := Inherited.select heap seen
    exact ⟨_,(Inherited.original heap valid name seen yields).mpr (StringGet.completed heap v)⟩
  | none =>
    rw [UniqueGet.answerAt] at seen
    cases miss : o.own (.string word) with
    | some => rw [miss] at seen; cases seen
    | none =>
      rw [miss] at seen
      exact False.elim (allowed miss ((IndexReport.excluded _ _).mp seen))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.original
#print axioms JsProof.JSCert.Source.Inherited.legacy_iff
#print axioms JsProof.JSCert.Source.Inherited.exists_iff
