import JPreservationNumericCounter
import JPreservationLoopExample

/-!
Two tests of the same side-effecting condition. The terminal false test
performs a real write, and its state is the state returned by the loop.
The body runs exactly once. The loop's saved completion is independent
of the value produced by either decrement.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

open Local (Cell Resolution reference)
variable {key : E .t_string} {addr : T} {strict free : Bool}
  {holdsAt : St → T → Prop} {frame : St → St → Prop}

open ExactArithmetic

def subtractOne (v : T) := change v .sub (.ofNat 1)
def repeatOnce (v body : T) := Loop.loop Loop.plain (subtractOne v) body

structure Count (cfg : Input) (st : St) (cx : Ctx) (key : E .t_string)
    (start mid post : St) : Prop where
  setup : Effect cfg st.val cx.val (declare key.val (.ofNat 2)) start.val (result "normal" emptyRV)
  first : Evaluation cfg start cx (subtractOne key.val) mid (num (.ofNat 1))
  last : Evaluation cfg mid cx (subtractOne key.val) post (num .posZero)

theorem Access.count (h : Access cfg cx key strict addr holdsAt frame)
    (bridge : Projects (Execution.Derives cfg)) (seen : holdsAt st v) :
    ∃ start mid post, Count cfg st cx key start mid post ∧ frame st post ∧
      holdsAt start (num (.ofNat 2)) ∧ holdsAt mid (num (.ofNat 1)) ∧
      holdsAt post (num .posZero) := by
  obtain ⟨start,init,before,set⟩ := h.initialize bridge seen (.ofNat 2)
  obtain ⟨mid,first,during,one⟩ := h.update bridge set .sub
    ((math_iff .sub).mp two_minus_one)
  obtain ⟨post,last,after,zero⟩ := h.update bridge one .sub
    ((math_iff .sub).mp one_minus_one)
  exact ⟨_,_,_,⟨init,first,last⟩,h.trans before (h.trans during after),set,one,zero⟩

theorem Count.ready {body r : T} (h : Count cfg st cx key start mid post)
    (ran : Effect cfg mid.val cx.val body mid.val r) :
    Loop.Ready start.val cx.val Loop.plain (subtractOne key.val) body emptyRV :=
  ⟨⟨Loop.plain_source,h.first.source,ran.source,Loop.plain_typed,h.first.typed,ran.statement⟩,
    h.first.state,start.property,h.first.context,cx.property,.empty⟩

theorem Count.schedule {body r : T} (h : Count cfg st cx key start mid post)
    (bridge : Projects (Execution.Derives cfg))
    (ran : Effect cfg mid.val cx.val body mid.val r)
    (progress : Loop.mode Loop.plain r = .again) :
    Loop.Schedule cfg cx.val Loop.plain (subtractOne key.val) body start.val emptyRV 1 post.val
      (result "normal" (Loop.update emptyRV r)) := by
  have yes := h.first.test bridge
  have no := h.last.test bridge
  have truth : Branch.truth (num (.ofNat 1)) = true := by decide +kernel
  have falsity : Branch.truth (num .posZero) = false := by decide +kernel
  rw [truth] at yes
  rw [falsity] at no
  exact .more ⟨mid.val,yes,ran⟩ progress (.halt no)

theorem Count.effect {body r : T} (h : Count cfg st cx key start mid post)
    (bridge : Projects (Execution.Derives cfg))
    (ran : Effect cfg mid.val cx.val body mid.val r)
    (progress : Loop.mode Loop.plain r = .again) :
    Effect cfg start.val cx.val (repeatOnce key.val body) post.val
      (result "normal" (Loop.update emptyRV r)) :=
  (h.schedule bridge ran progress).effect (h.ready ran)

end JsProof.JSCert.Typed.Invariant.Numeric
