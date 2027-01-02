import JSourceArgumentsFactory

/-! Instantiate the previously conditional constructor in the proof for parsed mutable functions. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

variable {mapPtr : E .t_object_loc} {sub : E (.seq .t_string)}
  {given : E (.seq .t_value)} {chain : E (.seq .t_env_loc)}

variable {src : String} {cmds : List Param.Command} {outer : List T}

def ArgObject.Agreement (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (fn : E .t_object_loc) (l : T) (src : String) (cmds : List Param.Command) (vs : List Flow.Val) :=
  ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
    ∃ n, ∃ next ready t : E .t_state,
      Formal.Binds cfg st cx vs l GuardInput.key true next ∧
      Response cfg next cx (.node "spec_binding_inst_arg_obj"
        [fn.val,ls [GuardInput.key],Formal.argv vs,l,yes]) (normalOut ready.val emptyRV) ∧
      getKey ((getKey (ready.val.atN 1) l).atN 0) (units arguments) =
        pair Immutable.fixed (ArgObject.addr n) ∧
      ArgObject.Contents ready.val n vs ∧
      Param.Slot ready cx (GuardInput.actual vs) ∧ Param.Slot t cx (Param.result cmds vs) ∧
      (∀ out, Control.Runs cfg ready.val cx.val (Sequence.block (Param.body cmds)) out ↔
        out = Param.output t (Param.result cmds vs)) ∧
      (∀ w s, Control.Runs cfg ready.val cx.val (Sequence.block (Param.body cmds)) (Param.output t w) ↔
        Flow.Runs (system (Param.program cmds)) (call (Param.program cmds) "run" vs) s (.ok w) s)

theorem ArgObject.program (cfg : Input) (ok : fn.val.ok = true)
    (accepted : Param.accept src = some cmds)
    (record : Record st.val l nilV) (context : Typed.Invariant.Context st.val cx.val)
    (strict : cx.val.atN 3 = Concrete.flag true) (first : (cx.val.atN 0).args = l :: outer)
    (thrower : LiveAccessor st.val (some 73))
    (input : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) :
    ArgObject.Agreement cfg st cx fn l src cmds vs := by
  let next := record.installed GuardInput.name false input.input
  have cell : Cell next.val l (Immutable.singleton (GuardInput.actual vs))
      GuardInput.key false (.val (GuardInput.actual vs)) :=
    record.install GuardInput.name false input.input
  have growth : Later st.val next.val :=
    (record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))).later
  obtain ⟨post,n,create,keep,contents⟩ := ArgObject.factory cfg ok cell.state
    (context.later growth) (growth.accessor _ thrower) (input.later growth) formatted
  obtain ⟨contract,start,ready,after,bind,install,ref,heap,slot,stored,unique,flow⟩ :=
    Immutable.program accepted record context strict first input ArgObject.formal_eq rfl create keep
  refine ⟨contract,n,start,ready,after,bind,install,ref,?_,slot,stored,unique,flow⟩
  unfold ArgObject.Contents getObj
  rw [heap]
  exact contents

theorem ArgObject.initial (cfg : Input) (ok : fn.val.ok = true)
    (accepted : Param.accept src = some cmds)
    (input : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    ∃ st cx l, ArgObject.Agreement cfg st cx fn l src cmds vs := by
  have context := initial_typed_context (b:=Branch.bit true) (v:=true) rfl
  obtain ⟨n,frame⟩ := Local.FreshEval.available initial_typed_state context
  have strict : (F.execution_ctx_initial_1 (Branch.bit true)).val.atN 3 = Concrete.flag true := by
    rw [Typed.Invariant.projection (v:=true) rfl]
    rfl
  have live : LiveAccessor F.state_initial_0.val (some 73) := by rw [state_projection]; exact thrower_live
  exact ⟨_,_,_,ArgObject.program cfg ok accepted frame.record frame.layout.context
    (frame.inherits.2.trans strict) frame.lexical (frame.layout.growth.accessor _ live)
    (input.later frame.layout.growth) (ArgObject.decimal small)⟩

theorem ArgObject.omitted (cfg : Input) (ok : fn.val.ok = true) :
    ∃ st cx l, ArgObject.Agreement cfg st cx fn l Param.example [.reset true] [] :=
  ArgObject.initial cfg ok Param.parsed (by intro _ h; cases h) (by decide)

theorem ArgObject.repeated (cfg : Input) (ok : fn.val.ok = true) (x : Values.Number) :
    ∃ st cx l, ArgObject.Agreement cfg st cx fn l Param.mixed
      [.write true,.reset false,.write false,.reset true]
      [.object 21,.object 21,.primitive (.number x)] := by
  apply ArgObject.initial cfg ok Param.mixed_ok _ (by change 3 ≤ 10^10; decide)
  obtain ⟨_,a⟩ := initial_typed_state.allocation
  have live : Typed.Invariant.Value F.state_initial_0.val (.val (.object 21)) :=
    .object (initial_typed_state.objects _ (a.preallocated 21 (by decide +kernel))).live
  intro v member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact live
  · exact live
  · exact .primitive (.number _)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.program
#print axioms JsProof.JSCert.Source.ArgObject.initial
#print axioms JsProof.JSCert.Source.ArgObject.omitted
#print axioms JsProof.JSCert.Source.ArgObject.repeated
