import JSourceReadCall

/-! A caller can evaluate a typed Get without a proposed result.
    Scan the ordinary table first and use the unsigned, round-tripped
    spelling only on a miss. No descriptor or expectation is supplied. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
variable {x : Datum}

def StringGet.scan (o : Object) (str : Text) (valid : Text.Valid word) : Option Descriptor :=
  match o.own (.string word) with
  | some d => some d
  | none => do
    let i ← StringOwn.index (HeapReplay.key valid)
    let u ← Text.unitAt str i
    return .data (.primitive (.text [u])) false true false

def StringGet.pick : Option Descriptor → Option Objects.Value
  | none => some .undef
  | some (.data v _ _ _) => some v
  | some (.accessor ..) => none

def StringGet.run (_heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    Option (E .t_out) :=
  let desc := StringGet.scan o str valid
  if desc.isSome || StringExotic.available word then
    (StringGet.pick desc).map (StringGet.done st)
  else none

theorem StringGet.scan_eq (o : Object) (str : Text) (valid : Text.Valid word) :
    StringGet.scan o str valid = StringIndex.own str o (.string word) := by
  unfold StringGet.scan
  rw [StringOwn.scanner (k:=HeapReplay.key valid) (word:=word) rfl]
  rfl

theorem StringGet.pick_iff : StringGet.pick d = some v ↔ UniqueGet.Yields d v := by
  constructor
  · intro h
    cases d with
    | none => cases h; exact .none
    | some desc =>
      cases desc with
      | data => cases h; exact .data
      | accessor => cases h
  intro h
  cases h <;> rfl

theorem StringGet.Safe.primitive (safe : StringGet.Safe o) (size : str.length ≤ Arrays.maxLength)
    (word : Text) :
    ∃ x, UniqueGet.Yields (StringIndex.own str o (.string word)) (.primitive x) := by
  rw [StringIndex.own]
  cases hit : o.own (.string word) with
  | some desc =>
    obtain ⟨_,_,_,_,rfl⟩ := safe.fields _ _ hit
    exact ⟨_,.data⟩
  | none =>
    cases found : StringIndex.property str (.string word) with
    | none => exact ⟨_,.none⟩
    | some desc =>
      obtain ⟨_,_,_,rfl⟩ := (StringIndex.property_iff size).mp found
      exact ⟨_,.data⟩

theorem StringGet.determined {a b : Objects.Value} {s t : T}
    (eq : normalOut s (.val a) = normalOut t (.val b)) : s = t ∧ a = b := by
  have bits := pair_args (T.node.inj eq).2
  exact ⟨bits.1,T.val.inj (congrArg (fun y => y.atN 1) bits.2)⟩

theorem StringGet.run_eq (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (licensed : StringIndex.own str o (.string word) = none → StringExotic.available word = true)
    (yields : UniqueGet.Yields (StringIndex.own str o (.string word)) v) :
    StringGet.run heap valid = some (StringGet.done st v) := by
  have ok : (StringIndex.own str o (.string word)).isSome || StringExotic.available word := by
    cases e : StringIndex.own str o (.string word) with
    | some => rfl
    | none => simp [licensed e]
  rw [StringGet.run,StringGet.scan_eq]
  simp only [ok,ite_true,StringGet.pick_iff.mpr yields,Option.map_some]

theorem StringGet.run_iff (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (licensed : StringIndex.own str o (.string word) = none → StringExotic.available word = true) :
    StringGet.run heap valid = some out ↔
      StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) := by
  obtain ⟨x,yields⟩ := heap.safe.primitive heap.layout.bound word
  rw [StringGet.run_eq heap valid licensed yields,
      StringGet.iff heap valid rfl licensed yields,
      ← StringGet.completed heap,Option.some.injEq]
  exact ⟨fun eq => eq ▸ rfl,fun eq => (Subtype.ext eq).symm⟩

def StringGet.Observes (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (v : Objects.Value) :=
  ∃ (valid : Text.Valid word) (out : E .t_out),
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ∧
    out.val = normalOut st.val (.val v)

theorem StringGet.observes (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (licensed : StringIndex.own str o (.string word) = none → StringExotic.available word = true) :
    StringGet.Observes cfg st cx l word v ↔
      UniqueGet.Yields (StringIndex.own str o (.string word)) v := by
  constructor
  · rintro ⟨good,out,run,answer⟩
    obtain ⟨_,yields⟩ := heap.safe.primitive heap.layout.bound word
    have got := (StringGet.iff heap good rfl licensed yields).mp run
    exact (StringGet.determined (got.symm.trans answer)).2 ▸ yields
  intro yields
  exact ⟨valid,_,(StringGet.iff heap valid rfl licensed yields).mpr
    (StringGet.completed heap _),StringGet.completed heap _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.scan_eq
#print axioms JsProof.JSCert.Source.StringGet.pick_iff
#print axioms JsProof.JSCert.Source.StringGet.Safe.primitive
#print axioms JsProof.JSCert.Source.StringGet.determined
#print axioms JsProof.JSCert.Source.StringGet.run_eq
#print axioms JsProof.JSCert.Source.StringGet.run_iff
#print axioms JsProof.JSCert.Source.StringGet.observes
