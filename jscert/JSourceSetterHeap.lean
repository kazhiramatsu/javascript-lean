import JSourceSetterObserve

/-! Prepare the three concrete JSCert heaps and link each raw write
    to the expected post-state or to an allocated TypeError. -/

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

def Setter.Example.descriptor : Setter.Example → Descriptor
  | .echo => Setter.echo
  | .thrower => Accessor.onlySet
  | .missing => Accessor.reflector

theorem Setter.Example.live (sample : Setter.Example) :
    LiveDescriptor initial sample.descriptor := by
  cases sample with
  | echo => exact Setter.echo_live
  | thrower => exact Accessor.onlySet_live
  | missing => exact Accessor.reflector_live

def Setter.Example.start (sample : Setter.Example) (valid : Text.Valid word) :=
  Accessor.heap valid sample.live

def Setter.Example.fails (sample : Setter.Example) (strict : Bool) : Bool :=
  match sample with
  | .echo => false
  | .thrower => true
  | .missing => strict

def Setter.Example.error (sample : Setter.Example) (valid : Text.Valid word) :=
  let h := Accessor.final valid sample.live
  TypeErrorBox.thrown h.state h.alloc

theorem Setter.Example.raw (sample : Setter.Example) (valid : Text.Valid word)
    (value : x.val.ok = true) (strict : Bool) :
    let s := sample.start valid
    Execution.Derives cfg (.expr s cx (F.spec_object_put_4 (addressOf 65538)
      (HeapReplay.key valid) x (StringDefine.throwing strict)) out) ↔
        out = if sample.fails strict then sample.error valid else F.out_void_1 s := by
  cases sample with
  | echo => exact Setter.accepts valid value (StringDefine.clean strict)
  | thrower => exact Setter.throws valid value (StringDefine.clean strict)
  | missing => exact Setter.absent_setter valid value

def Setter.literal (lit : Window.Literal syntaxTree (.val (.primitive d))) :=
  F.expr_literal_1 ⟨syntaxTree,lit.typed⟩

theorem Setter.evaluate (sample : Setter.Example) (valid : Text.Valid word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict : Bool) :
    Local.Evaluation cfg (sample.start valid) (Receiver.context 65538 strict)
      (Setter.literal lit).val (sample.start valid) (StringPut.item (.primitive d)).val := by
  have state := (Accessor.final valid sample.live).state
  have code : (Setter.literal lit).val = .node "expr_literal" [syntaxTree] :=
    node_eq r256 (single_ok lit.source.clean)
  rw [code,StringPut.value]
  exact Local.evaluated state (Receiver.live state (Receiver.child valid sample.live) strict)
    (execution_projects cfg) (.literal lit)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.live
#print axioms JsProof.JSCert.Source.Setter.Example.raw
#print axioms JsProof.JSCert.Source.Setter.evaluate
