import JSourceCallReaderParser

/-! The token grammar is unambiguous. Reading a generated expression
recovers its exact command and argument trees, leaving any following
tokens untouched. This also proves that a nonempty suffix is rejected. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}

def Reads (plan : Surface) :=
  ∀ fuel rest, 2 * (emit plan).length ≤ fuel →
    expr fuel (emit plan ++ rest) = some (plan,rest)

def Collects (args : List Surface) :=
  ∀ fuel rest, 2 * (emitArgs args).length < fuel →
    actuals fuel (emitArgs args ++ rest) = some (args,rest)

theorem read_call (cmds : List Param.Command) (tail : Collects args) :
    Reads (.call cmds args) := by
  intro fuel rest ok
  simp only [emit,head,List.length_append,List.length_cons,List.length_nil] at ok
  cases fuel with
  | zero => omega
  | succ n =>
    have good := tail n rest (by omega)
    simp only [emit,head,List.append_assoc,List.cons_append,List.nil_append,expr,commands_emit,
      bind,Option.bind,good,pure]

theorem read_cons (first : Reads plan) (tail : Collects args) :
    Collects (plan :: args) := by
  intro fuel rest ok
  rw [emitArgs,List.length_append,List.length_append] at ok
  cases fuel with
  | zero => omega
  | succ n =>
    have enough := emit_length plan
    have h := first n ((sep args ++ emitArgs args) ++ rest) (by omega)
    rw [emitArgs,List.append_assoc,actuals,ite_eq_right (emit_start _ _),h]
    cases args with
    | nil => rfl
    | cons a more =>
      have t := tail n rest (by omega)
      simp only [sep,List.cons_append,List.nil_append,bind,Option.bind,t,joinArg]

theorem round_trip : (∀ plan, Reads plan) ∧ (∀ args, Collects args) := by
  refine CallTree.mutual_induction ?_ (fun cmds _ h => read_call cmds h)
    ?_ (fun _ _ h k => read_cons h k)
  · intro fuel rest ok
    rw [emit,List.length_singleton] at ok
    cases fuel with
    | zero => omega
    | succ n => rfl
  · intro fuel rest ok
    cases fuel with
    | zero => omega
    | succ n => rfl

theorem read_prefix (plan : Surface) (rest : Tokens) :
    expr (2 * (emit plan ++ rest).length) (emit plan ++ rest) = some (plan,rest) :=
  round_trip.1 plan _ _ (by rw [List.length_append]; omega)

theorem decode_emit (plan : Surface) : decode (emit plan) = some plan :=
  decode_iff.mpr (by simpa using read_prefix plan [])

theorem trailing (plan : Surface) {rest : Tokens} (more : rest ≠ []) :
    decode (emit plan ++ rest) = none := by
  rw [decode,read_prefix]
  cases rest with
  | nil => exact (more rfl).elim
  | cons => rfl

theorem injective {a b : Surface} (same : emit a = emit b) : a = b :=
  Option.some.inj ((decode_emit a).symm.trans ((congrArg decode same).trans (decode_emit b)))

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.read_call
#print axioms JsProof.JSCert.Source.CallReader.read_cons
#print axioms JsProof.JSCert.Source.CallReader.round_trip
#print axioms JsProof.JSCert.Source.CallReader.read_prefix
#print axioms JsProof.JSCert.Source.CallReader.decode_emit
#print axioms JsProof.JSCert.Source.CallReader.trailing
#print axioms JsProof.JSCert.Source.CallReader.injective
