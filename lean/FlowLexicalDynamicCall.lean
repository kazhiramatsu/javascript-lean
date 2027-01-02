import FlowLexicalDynamicEval
import FlowReturnFlowCall
import Test262LexicalDynamicRun

/-!
Dynamic Function creation has its own directive and allocates metadata
without entering the body. Calling the result enters a frame containing
the mapped arguments object. The function boundary discards an expression
value unless an explicit return transfers it to the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalDynamicComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Objects (Object)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff declare declare_eq lift_store)
open LexicalDynamic (Frame Statement Restricted localName freshRealm intrinsic mapped created)
variable {s t : Frame} {g : Object} {x : Restricted} {act : Statement}
  {v : V} {slot : Option V} {direct caller deletable : Bool}
open LexicalDynamic (Body Answer early)
variable {b : LexicalDynamic.Body} {out : LexicalDynamic.Answer}
open LexicalDynamic (Generated callable)
open ReturnFlowComposition (invoke invoke_eq)
variable {fn : Generated} {answer : Except V V}


def construct {W : Type} (caller : Bool) (b : LexicalDynamic.Body) :
    Code W (Except Runtime.Error Generated) :=
  if early .constructor caller b then .done (.error .syntaxError)
  else .done (.ok ⟨callable "anonymous",b⟩)

def make {W : Type} (caller : Bool) (b : LexicalDynamic.Body) : Code W Generated :=
  (construct caller b).bind fun result => fetch result.toOption .done

theorem construct_eq {W : Type} (caller : Bool) (b : LexicalDynamic.Body) (s : W) :
    effect (construct caller b) s = some (LexicalDynamic.construct caller b,s) := by
  unfold construct LexicalDynamic.construct
  cases early .constructor caller b <;> rfl

theorem make_eq {W : Type} (caller : Bool) (b : LexicalDynamic.Body) (s : W) :
    effect (make caller b) s = (LexicalDynamic.make caller b).map (fun f => (f,s)) := by
  rw [make,sequence,construct_eq,LexicalDynamic.make]
  cases LexicalDynamic.construct caller b <;> rfl

theorem made {W : Type} {s t : W} :
    Trace (make caller b) s fn t ↔
      b.directive = false ∧ fn = ⟨callable "anonymous",b⟩ ∧ s = t := by
  rw [Trace,trace_iff,make_eq,LexicalDynamic.make,← and_assoc,← LexicalDynamic.construct_iff]
  cases LexicalDynamic.construct caller b with
  | error => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | ok v =>
    constructor <;> intro h
    · cases h; exact ⟨rfl,rfl⟩
    · obtain ⟨eq,rfl⟩ := h
      cases eq
      rfl

def generated (act : Statement) : Code Frame (TryFlow.Result V) :=
  (step false act).bind fun slot => .done (.normal slot)

theorem generated_eq (act : Statement) (s : Frame) :
    effect (generated act) s = LexicalDynamic.dynamicBody act s := by
  rw [generated,sequence,step_eq,LexicalDynamic.dynamicBody]; rfl

def directBody (caller : Bool) (b : LexicalDynamic.Body) : Code Frame (TryFlow.Result V) :=
  (perform true caller b).bind fun
    | .syntaxError => .done (.thrown (.object 13))
    | .normal x => .done (.normal (some x))

theorem direct_eq (caller : Bool) (b : LexicalDynamic.Body) (s : Frame) :
    effect (directBody caller b) s = LexicalDynamic.directBody caller b s := by
  rw [directBody,sequence,perform_eq,LexicalDynamic.directBody]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> rfl

theorem called : Trace (invoke .undef (generated act)) ⟨g,some mapped⟩ answer t ↔
    (∃ slot, Trace (step false act) ⟨g,some mapped⟩ slot t) ∧ answer = .ok .undef := by
  rw [Trace,trace_iff,invoke_eq (generated_eq act)]
  change LexicalDynamic.invoke act g = some (answer,t) ↔ _
  rw [LexicalDynamic.invoke_iff]
  constructor
  · rintro ⟨slot,hit,ok⟩; exact ⟨⟨slot,step_iff.mpr hit⟩,ok⟩
  · rintro ⟨⟨slot,hit⟩,ok⟩; exact ⟨slot,step_iff.mp hit,ok⟩

end JsProof.Test262.LexicalDynamicComposition
