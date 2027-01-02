import JSourceInvokeFailureHeap
import JSourceInvokeInitial

/-! For every accepted body, an argument exception prevents entry.
The concrete example evaluates the JSCert translation of the identity
body in (function(x) { "use strict"; return x; })({}, ({})({}), {}).
Only the inner callee and its argument are allocated after the first
argument. The exception occupies the next slot. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {k count : Nat} {b : Creation.Build st scope cmds source n}

theorem Failure.closure (h : Failure cfg cx b k count post) :
    let final := TypeErrorBox.after h.state h.effects.next
    Creation.Resident final n (Creation.complete n) (text "Function")
      (Creation.methods scope cmds source) ∧
    Creation.Resident final (n+1) (Creation.prototype n) Creation.protoLabel nilV := by
  refine ⟨b.function.move h.footprint.1 (h.existing b.slots.object),
    b.proto.move h.footprint.1 (h.existing ?_)⟩
  rw [b.proto.heap.found]
  exact ⟨_,_,_,rfl,text_clean _,Catch.nil_ok⟩

theorem Failure.never_normal (h : Failure cfg cx b k count post) (clean : (tree rest).ok = true)
    (run : Execution.Derives cfg (.expr st cx (immediate cmds source (failing k count rest)) out))
    (state value : T) : out.val ≠ normalOut state value := by
  rw [(h.iff clean).mp run]
  intro eq
  have wrong := (pair_args (T.node.inj eq).2).2
  cases wrong

theorem initial_failure {src : String} (cfg : Input) (accepted : Param.accept src = some cmds)
    (k count : Nat) :
    Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
    ∃ (n : Nat) (b : Creation.Build F.state_initial_0 Binding.root cmds (Binding.origin src) n)
      (post : St), Failure cfg Binding.caller b k count post := by
  obtain ⟨n,_,placed⟩ := Binding.placement src cmds
  obtain ⟨b,_⟩ := Creation.build placed Binding.caller_thrower
  exact ⟨(Param.contract_iff accepted _).mpr rfl,n,b,
    failure b Binding.caller_ctx Creation.capture cfg k count⟩

def skipped := immediate [] (Binding.origin identity) (failing 1 1 [WithStmt.literal])

theorem skipped_object (cfg : Input) :
    ∃ (n : Nat) (b : Creation.Build F.state_initial_0 Binding.root [] (Binding.origin identity) n)
      (post : St), Failure cfg Binding.caller b 1 1 post ∧
    let final := TypeErrorBox.outHeap post (n+5)
    (∃ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller skipped out)) ∧
    (∀ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller skipped out) ↔
      out.val = done final (result "throw" (ArgObject.addr (n+5)))) ∧
    (∀ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller skipped out) ↔
      Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
        (immediate [] (Binding.origin identity) (failing 1 1 [])) out)) ∧
    getObj final (ArgObject.addr (n+2)) = WithStmt.shape ∧
    getObj final (ArgObject.addr (n+3)) = WithStmt.shape ∧
    getObj final (ArgObject.addr (n+4)) = WithStmt.shape ∧
    getObj final (ArgObject.addr (n+5)) = TypeErrorBox.raw ∧
    final.atN 1 = F.state_initial_0.val.atN 1 ∧
    Allocation final (n+6) ∧
    ¬Bound (final.atN 0) (ArgObject.addr (n+6)) := by
  obtain ⟨_,n,b,post,h⟩ := initial_failure cfg Param.identity 1 1
  have ok : (tree [WithStmt.literal]).ok = true := by
    change (ls [WithStmt.literal.val]).ok = true
    rw [ls,T.ok]
    exact single_ok WithStmt.literal_source.clean
  obtain ⟨out,run,_⟩ := h.run ok
  obtain ⟨_,allocated,error,env⟩ := h.footprint
  exact ⟨n,b,post,h,⟨out,run⟩,fun _ => h.iff ok,
    fun _ => h.independent ok (rest := []) Catch.nil_ok,
    h.objects (i := 0) (by decide),h.objects (i := 1) (by decide),
    h.objects (i := 2) (by decide),error,env,allocated,
    (h.no_extra (i := n+6) (Nat.lt_succ_self _)).1⟩

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Failure.closure
#print axioms JsProof.JSCert.Source.Invoke.Failure.never_normal
#print axioms JsProof.JSCert.Source.Invoke.initial_failure
#print axioms JsProof.JSCert.Source.Invoke.skipped_object
