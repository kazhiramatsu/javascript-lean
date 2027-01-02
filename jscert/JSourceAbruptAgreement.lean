import JSourceAbruptObserve

/-! The comparison relates exact statement outcomes to the pinned
    object operations and counts arguments as well as calls. -/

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

variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {entry : E .t_state} {a : E .t_resvalue}
  {lhs rhs : E .t_expr} {expr : E .t_ext_expr}
variable {syntaxTree : T} {d : Datum}

theorem Setter.Example.failure_agreement (sample : Setter.Example)
    (valid : Text.Representable word) (lit : Window.Literal syntaxTree (.val (.primitive d)))
    (cfg : Input) (strict dot : Bool) (fails : sample.fails strict = true)
    (outer : List Bool) (out : E .t_out) :
    let s := sample.start valid.1
    let e := Setter.chain valid outer (Setter.source valid dot lit)
    let v := Objects.Value.primitive d
    Execution.Derives cfg (.stat s (Receiver.context 65538 strict) (F.stat_expr_1 e) out) ↔
      ∃ h, Stops.finish sample.run word strict outer
        (Stops.write sample.run word strict v (sample.graph word)) = some (.typeError,h) ∧
        Setter.project s .typeError = some out.val ∧
        h.extra = (match sample with | .thrower => [(3,.object 2,[v])] | _ => []) := by
  intro s e v
  refine (sample.thrown valid lit cfg strict dot fails outer).trans ?_
  constructor
  · intro image
    exact ⟨_,sample.no_outer_call word v strict fails outer,congrArg some image.symm,
      sample.log_on_failure word v strict fails⟩
  · rintro ⟨_,_,image,_⟩
    exact (Option.some.inj image).symm

theorem Accessor.failure_agreement (valid : Text.Representable word)
    (cfg : Input) (strict dot : Bool) (outer : List Bool) (out : E .t_out) :
    let sample := Accessor.Example.restricted
    let s := Accessor.poisoned valid.1
    let e := Setter.chain valid outer (Receiver.access (HeapReplay.key valid.1) dot)
    Execution.Derives cfg (.stat s (Receiver.context 65538 strict) (F.stat_expr_1 e) out) ↔
      ∃ h, Stops.finish sample.run word strict outer
        (Objects.get sample.run (sample.graph word) 2 (.string word) (.object 2) 2) =
          some (.typeError,h) ∧
        Accessor.project s .typeError = some out.val ∧ h.extra = [(3,.object 2,[])] := by
  intro sample s e
  refine (Accessor.thrown valid cfg strict dot outer).trans ?_
  constructor
  · intro image
    exact ⟨_,Accessor.no_outer_call word strict outer,congrArg some image.symm,
      Accessor.only_read word⟩
  · rintro ⟨_,_,image,_⟩
    exact (Option.some.inj image).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.failure_agreement
#print axioms JsProof.JSCert.Source.Accessor.failure_agreement
