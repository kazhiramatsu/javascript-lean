import JSourceAbruptChain

/-! A throwing setter or a missing setter in strict code. The inner
    assignment allocates one TypeError before the outer writes are skipped. -/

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

theorem Setter.Example.stops (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool)
    (fails : sample.fails strict = true) :
    Stops cfg (sample.start valid.1) (Receiver.context 65538 strict)
      (Setter.source valid dot lit) (sample.error valid.1) := by
  have h := Accessor.final valid.1 sample.live
  have target := Receiver.target h.state (Receiver.child valid.1 sample.live)
    (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
  have right := Setter.evaluate sample valid.1 lit cfg strict
  refine Stops.of_expression (Stops.assign_clean target.source.clean right.source.clean)
    (Receiver.type_error h.state h.alloc) ?_
  intro o
  rw [sample.run_iff valid lit cfg strict dot]
  simp only [Setter.Example.output,fails,ite_true]

theorem Setter.Example.stopped_chain (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool)
    (fails : sample.fails strict = true) (outer : List Bool) :
    Stops cfg (sample.start valid.1) (Receiver.context 65538 strict)
      (Setter.chain valid outer (Setter.source valid dot lit)) (sample.error valid.1) :=
  Stops.chain (Accessor.final valid.1 sample.live).state (Receiver.child valid.1 sample.live)
    valid outer (sample.stops valid lit cfg strict dot fails)

theorem Setter.Example.thrown (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool)
    (fails : sample.fails strict = true) (outer : List Bool) :
    let s := sample.start valid.1
    let e := Setter.chain valid outer (Setter.source valid dot lit)
    Execution.Derives cfg (.stat s (Receiver.context 65538 strict) (F.stat_expr_1 e) out) ↔
      out.val = done (TypeErrorBox.outHeap s 3) (Concrete.result "throw" (Heap.address 3)) := by
  have h := Accessor.final valid.1 sample.live
  have eq := TypeErrorBox.abrupt h.state h.alloc
  exact (sample.stopped_chain valid lit cfg strict dot fails outer).statement.trans
    ⟨fun he => he ▸ eq,fun he => Subtype.ext (he.trans eq.symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.stops
#print axioms JsProof.JSCert.Source.Setter.Example.stopped_chain
#print axioms JsProof.JSCert.Source.Setter.Example.thrown
