import JSourceSetterHeap

/-! Execute a complete member or computed-key assignment AST. The
    call returns an object in the success case and the enclosing
    assignment returns its literal right-hand operand. -/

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

def Setter.source (valid : Text.Representable word) (dot : Bool)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) :=
  F.expr_assign_3 (Receiver.access (HeapReplay.key valid.1) dot) F.None_0 (Setter.literal lit)

def Setter.Example.output (sample : Setter.Example) (valid : Text.Valid word)
    (strict : Bool) (d : Datum) : E .t_out :=
  if sample.fails strict then sample.error valid else
    F.out_ter_2 (sample.start valid) (StringPut.item (.primitive d))

theorem Setter.Example.run_iff (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool) :
    Execution.Derives cfg (.expr (sample.start valid.1) (Receiver.context 65538 strict)
      (Setter.source valid dot lit) out) ↔ out = sample.output valid.1 strict d := by
  let h := Accessor.final valid.1 sample.live
  have target := Receiver.target h.state (Receiver.child valid.1 sample.live)
    (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
  have rhs := Setter.evaluate sample valid.1 lit cfg strict
  unfold Setter.source Setter.Example.output
  have put := fun written => sample.raw (out:=written) (cfg:=cfg)
    (cx:=Receiver.context 65538 strict) valid.1 (StringPut.clean (.primitive d)) strict
  split
  · rename_i bad
    apply Setter.exits (l:=addressOf 65538) (key:=HeapReplay.key valid.1) target rhs rfl rfl
    · intro written
      simpa only [bad,ite_true] using put written
    · exact Receiver.type_error h.state h.alloc
  · rename_i good
    apply Setter.returns_rhs (l:=addressOf 65538) (key:=HeapReplay.key valid.1)
      target rhs rfl rfl _ h.state
    intro written
    simpa only [ite_eq_right good,Setter.Example.start] using put written

theorem Setter.Example.produced (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool) :
    ∃ output, Execution.Derives cfg (.expr (sample.start valid.1)
      (Receiver.context 65538 strict) (Setter.source valid dot lit) output) :=
  ⟨_,(sample.run_iff valid lit cfg strict dot).mpr rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.run_iff
#print axioms JsProof.JSCert.Source.Setter.Example.produced
