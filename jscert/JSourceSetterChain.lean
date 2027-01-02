import JSourceSetterContinue

/-! Arbitrary finite chains of nested writes, mixing named and
    computed accesses to the same key. The innermost value reaches the
    enclosing statement, even when every write is silently ignored. -/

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

def Setter.chain (valid : Text.Representable word) (accesses : List Bool)
    (rhs : E .t_expr) : E .t_expr :=
  accesses.foldr (fun dot next =>
    F.expr_assign_3 (Receiver.access (HeapReplay.key valid.1) dot) F.None_0 next) rhs

theorem Setter.Example.chain (sample : Setter.Example) (valid : Text.Representable word)
    (strict : Bool) (ok : sample.fails strict = false) (accesses : List Bool)
    (right : Local.Evaluation cfg (sample.start valid.1) (Receiver.context 65538 strict)
      rhs.val (sample.start valid.1) x.val) :
    let s := sample.start valid.1
    Local.Evaluation cfg s (Receiver.context 65538 strict)
      (Setter.chain valid accesses rhs).val s x.val := by
  induction accesses with
  | nil => exact right
  | cons dot rest ih =>
    exact sample.step (rhs:=Setter.chain valid rest rhs) (x:=x) valid strict dot ok ih

theorem Setter.Example.statement (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict : Bool)
    (ok : sample.fails strict = false) (accesses : List Bool) :
    let s := sample.start valid.1
    let e := Setter.chain valid accesses (Setter.literal lit)
    Effect cfg s.val (Receiver.context 65538 strict).val (Local.asStatement e.val)
      s.val (Concrete.result "normal" (.val (.primitive d))) := by
  intro s e
  rw [← StringPut.value (.primitive d)]
  exact (sample.chain valid strict ok accesses
    (Setter.evaluate sample valid.1 lit cfg strict)).statement

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.chain
#print axioms JsProof.JSCert.Source.Setter.Example.statement
