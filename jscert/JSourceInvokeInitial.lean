import JSourceInvokeRun

/-! The Flow source selects an exported strict body with parameter x.
The JSCert term is an ES5 immediate invocation of that translated
body, with one fresh object expression per actual argument.
Agreement is for the body call at the resulting argument values,
not a claim that the surrounding JS syntax is accepted by Flow. -/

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

variable {src : String} {count : Nat}

def Initial (cfg : Input) (src : String) (cmds : List Param.Command) (count : Nat) :=
  Param.accept src = some cmds ∧
  Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
  ∃ (n : Nat) (b : Creation.Build F.state_initial_0 Binding.root cmds (Binding.origin src) n)
    (post after : St),
    ObjectsCall cfg Binding.caller b count post after ∧
    Allocation after.val (n + count + 5) ∧
    (∃ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
      (immediate cmds (Binding.origin src) (literals count)) out)) ∧
    (∀ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
      (immediate cmds (Binding.origin src) (literals count)) out) ↔
      out.val = DefaultCall.answer after (Param.result cmds (addresses (n+2) count))) ∧
    DefaultCall.Agrees cfg F.state_initial_0 Binding.caller
      (immediate cmds (Binding.origin src) (literals count)) after cmds (addresses (n+2) count)

theorem initial (cfg : Input) (accepted : Param.accept src = some cmds) (small : count ≤ 10^10) :
    Initial cfg src cmds count := by
  obtain ⟨n,_,placed⟩ := Binding.placement src cmds
  obtain ⟨b,_⟩ := Creation.build placed Binding.caller_thrower
  obtain ⟨post,after,call⟩ := objects b Binding.caller_ctx Creation.capture cfg count small
  obtain ⟨out,run,_⟩ := call.session.execution
  have alloc := call.footprint.final
  rw [show n+2+count+3 = n+count+5 by omega] at alloc
  exact ⟨accepted,(Param.contract_iff accepted _).mpr rfl,n,b,post,after,call,alloc,
    ⟨out,run⟩,fun _ => call.session.iff,call.session.agrees⟩

def identity := "export function run(x) { return x; }"
def orderedPair := immediate [] (Binding.origin identity) (literals 2)

theorem omitted (cfg : Input) :
    Initial cfg identity [] 0 ∧
    ∃ (after : St) (out : Out), Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
      (immediate [] (Binding.origin identity) (literals 0)) out) ∧
      out.val = normalOut after.val undef := by
  have done : Initial cfg identity [] 0 := initial cfg Param.identity (by decide)
  refine ⟨done,?_⟩
  obtain ⟨_,_,n,b,post,after,call,_⟩ := done
  exact ⟨after,call.session.execution⟩

theorem two_objects (cfg : Input) :
    Initial cfg identity [] 2 ∧
    ∃ (n : Nat) (b : Creation.Build F.state_initial_0 Binding.root [] (Binding.origin identity) n)
      (post after : St),
      ObjectsCall cfg Binding.caller b 2 post after ∧
      (∃ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller orderedPair out)) ∧
      (∀ other v, (∃ out, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller
        orderedPair out) ∧ out.val = DefaultCall.answer other v) ↔
          other = after ∧ v = fresh (n+2)) ∧
      (¬∃ out other, Execution.Derives cfg (.expr F.state_initial_0 Binding.caller orderedPair out) ∧
        out.val = DefaultCall.answer other (fresh (n+3))) ∧
      Allocation post.val (n+4) ∧ Allocation after.val (n+7) ∧
      Property.readOwn after.val (ArgObject.addr (n+5)) (.string (ByteIndex.digits 0)) =
        some (.fresh (fresh (n+2))) ∧
      Property.readOwn after.val (ArgObject.addr (n+5)) (.string (ByteIndex.digits 1)) =
        some (.fresh (fresh (n+3))) := by
  have done : Initial cfg identity [] 2 := initial cfg Param.identity (by decide)
  refine ⟨done,?_⟩
  obtain ⟨_,_,n,b,post,after,call,alloc,ran,_⟩ := done
  refine ⟨n,b,post,after,call,ran,call.session.observed,?_,call.operands.next,alloc,
    (call.actual (i := 0) (by decide)).2,(call.actual (i := 1) (by decide)).2⟩
  rintro ⟨out,other,run,bad⟩
  have impossible : fresh (n+3) = fresh (n+2) :=
    ((call.session.observed _ _).mp ⟨out,run,bad⟩).2
  have unequal : n+3+65536 = n+2+65536 := Objects.Value.object.inj impossible
  omega

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.initial
#print axioms JsProof.JSCert.Source.Invoke.omitted
#print axioms JsProof.JSCert.Source.Invoke.two_objects
