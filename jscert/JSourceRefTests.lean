import JSourceRefFollow

/-! Distinguish the value returned by the assignment from the next
    property read. Exercise the signed-index cut in both modes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

def StringRef.exampleAt (i : Nat) : StringWrite :=
  ⟨[97,98],ByteIndex.digits i,.text [120],(StringReplay.valid_iff _).mp (by decide),
    by decide,NumberInput.valid i,StringAdd.decimal i⟩

theorem StringRef.returns_rhs (cfg : Input) (entry : E .t_state) (cx : E .t_execution_ctx)
    (call : Calls BoxedBrand.State) :
    let j := StringRef.exampleAt 0
    let final := StringRef.exit j false false
    StringRef.Old j cfg entry cx false final ∧
    StringRef.Run j cfg entry cx false false final ∧
    final.val = normalOut j.before.val (units [120]) ∧
    StringGet.Observes cfg j.before cx j.ptr j.word (.primitive (.text [97])) ∧
    ¬ StringGet.Observes cfg j.before cx j.ptr j.word (.primitive (.text [120])) := by
  intro j final
  have prior := StringPut.prior (i:=0) (str:=[97,98]) j.size (by decide) (by decide)
  have saved := StringRef.ignored j (i:=0) rfl (by decide) cfg cx entry call (.object freshId)
  have ok := saved (.primitive (.text [97]))
  refine ⟨(StringRef.historical j).mpr ⟨_,prior,rfl⟩,ok.1,ok.2.1,ok.2.2.2.mpr rfl,?_⟩
  intro wrong
  have disagrees := (saved _).2.2.2.mp wrong
  change Objects.Value.primitive (.text [120]) = .primitive (.text [97]) at disagrees
  contradiction

theorem StringRef.throws (cfg : Input) (entry : E .t_state) (cx : E .t_execution_ctx) :
    let j := StringRef.exampleAt 0
    let final := StringRef.exit j true false
    StringRef.Old j cfg entry cx true final ∧
    StringRef.Run j cfg entry cx true false final ∧
    final.val = done (TypeErrorBox.outHeap j.before 2) (result "throw" (Total.Heap.address 2)) ∧
    ∀ out, StringRef.Old j cfg entry cx true out → out = final := by
  intro j final
  have prior := StringPut.prior (i:=0) (str:=[97,98]) j.size (by decide) (by decide)
  refine ⟨(StringRef.historical j).mpr ⟨_,prior,rfl⟩,
    (StringRef.blocked j (i:=0) rfl (by decide) cfg cx entry).1,StringRef.error_value j,?_⟩
  intro out old
  obtain ⟨d,seen,eq⟩ := (StringRef.historical j).mp old
  have hit : j.prior = some (some (StringIndex.data 97)) := prior
  rw [hit] at seen
  cases seen
  exact eq

theorem StringRef.signed_cut (cfg : Input) (entry : E .t_state) (cx : E .t_execution_ctx)
    (mode : Bool) :
    let j := StringRef.exampleAt 2147483648
    let final := StringRef.exit j mode true
    (∀ out, ¬ StringRef.Old j cfg entry cx mode out) ∧
    StringRef.Run j cfg entry cx mode true final ∧
    final.val = normalOut j.commit.val (units [120]) ∧
    StringGet.Observes cfg j.commit cx j.ptr j.word (.primitive (.text [120])) := by
  intro j final
  have fresh : j.current = none := by decide +kernel
  have prior : j.prior = none := (IndexReport.excluded j.text j.word).mpr rfl
  have written : StringRef.Run j cfg entry cx mode true final :=
    (StringRef.run_iff j).mpr ⟨by rw [fresh]; rfl,rfl⟩
  refine ⟨?_,written,StringRef.normal_value j (.inl rfl),?_⟩
  · intro out old
    obtain ⟨_,eq,_⟩ := (StringRef.historical j).mp old
    rw [prior] at eq
    cases eq
  · exact ⟨j.name,_,((StringAdd.after j.heap j.name j.value cfg cx).2 _).mpr
      (StringGet.completed (j.layout true) _),StringGet.completed (j.layout true) _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.returns_rhs
#print axioms JsProof.JSCert.Source.StringRef.throws
#print axioms JsProof.JSCert.Source.StringRef.signed_cut
