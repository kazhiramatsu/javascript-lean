import JSourceSetterRun

/-! Relate each completed source assignment to the exact test model
    outcome. The test log is checked separately from the source heap. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

variable {raised reply : E .t_out} {expr : E .t_ext_expr}
  {item : E .t_value} {returned : Objects.Value} {b : E .t_bool}
  {g : Option Nat} {en co : Bool} {n : Nat}
variable {lhs rhs : E .t_expr} {entry after : E .t_state}
  {j : Nat}
variable {syntaxTree : T} {d : Datum}

def Setter.project (s : E .t_state) : Objects.Completion Objects.Value → Option T
  | .normal (.primitive d) => some (normalOut s.val (.val (.primitive d)))
  | .typeError => some (done (TypeErrorBox.outHeap s 3) (Concrete.result "throw" (Heap.address 3)))
  | _ => none

theorem Setter.Example.completion (sample : Setter.Example) (valid : Text.Valid word)
    (strict : Bool) (d : Datum) :
    Setter.project (sample.start valid)
      (Setter.assigned strict (.primitive d) (sample.observation word (.primitive d))).1 =
      some (sample.output valid strict d).val := by
  have h := Accessor.final valid sample.live
  have ok : StateOK (sample.start valid).val := h.state
  have good := PropertyRef.out_eq ok.clean (StringPut.value (.primitive d))
  have bad : (sample.error valid).val = done (TypeErrorBox.outHeap (sample.start valid) 3)
      (Concrete.result "throw" (Heap.address 3)) := TypeErrorBox.abrupt h.state h.alloc
  cases sample <;> cases strict
  all_goals first | exact congrArg some good.symm | exact congrArg some bad.symm

theorem Setter.Example.agreement (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool)
    (out : E .t_out) :
    let s := sample.start valid.1
    let v := Objects.Value.primitive d
    Execution.Derives cfg (.expr s (Receiver.context 65538 strict)
      (Setter.source valid dot lit) out) ↔
      ∃ result, Objects.set sample.run (sample.graph word) 2 (.string word) v (.object 2) 2 =
        some result ∧ result = sample.observation word v ∧
        Setter.project s (Setter.assigned strict v result).1 = some out.val := by
  intro s v
  rw [sample.run_iff valid lit cfg strict dot]
  constructor
  · rintro rfl
    exact ⟨_,sample.measured word v,rfl,sample.completion valid.1 strict d⟩
  · rintro ⟨_,_,rfl,eq⟩
    exact Subtype.ext (Option.some.inj (eq.symm.trans (sample.completion valid.1 strict d)))

theorem Setter.Example.strict_agreement (sample : Setter.Example)
    (valid : Text.Representable word) (lit : Window.Literal syntaxTree (.val (.primitive d)))
    (cfg : Input) (dot : Bool) (out : E .t_out) :
    let s := sample.start valid.1
    let v := Objects.Value.primitive d
    Execution.Derives cfg (.expr s (Receiver.context 65538 true)
      (Setter.source valid dot lit) out) ↔
      ∃ result, Objects.strictSet sample.run (sample.graph word) 2 (.string word) v (.object 2) 2 =
        some result ∧ Setter.project s result.1 = some out.val := by
  intro s v
  rw [sample.run_iff valid lit cfg true dot,sample.strict_set]
  constructor
  · rintro rfl
    exact ⟨_,rfl,sample.completion valid.1 true d⟩
  · rintro ⟨result,hit,eq⟩
    cases Option.some.inj hit
    exact Subtype.ext (Option.some.inj (eq.symm.trans (sample.completion valid.1 true d)))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.completion
#print axioms JsProof.JSCert.Source.Setter.Example.agreement
#print axioms JsProof.JSCert.Source.Setter.Example.strict_agreement
