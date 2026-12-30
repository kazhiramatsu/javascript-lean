import Test262IntlDurationMixedArithmetic
import Test262IntlDurationPowerState

/-!
The source bag's two own values are used for all partial calculations
and later reread by ToDurationRecord. The naive sum reaches the unsafe
integer 2^53, but the exact normalized result is still below the limit.
Formatting text and unconsumed diagnostic text are projected by type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationMixed
open Values Objects


open Intl.Duration
open Intl.Digits.Access (Walk Entries walk peek literal plain)
open IntlDurationPower (service Event event)
open IntlDurationReject (stable)
open NumberOps (Exact isSafeInteger)
open GeneratorMeta (key)
open IntlBrand (r)
set_option exponentiation.threshold 4096

def Program.entries (p : Program) : Entries :=
  [("milliseconds",.primitive (.number p.x)),("microseconds",.primitive (.number p.y))]

def record : Record := {milliseconds:=ms,microseconds:=us}
def h := service.created

def operands := ["milliseconds","microseconds"]
def arguments := operands ++ operands ++ operands
def message := "toJSON" :: operands

structure Reads (p : Program) (o : Object) : Prop where
  first : peek o "milliseconds" = .primitive (.number p.x)
  second : peek o "microseconds" = .primitive (.number p.y)
  absent : peek o "toJSON" = .undef
  keys : o.ownKeys = operands.map key
  selected : ∀ call, Walk call (extend h p.entries) h.nodes.length o arguments
  formatter : ∀ call, Get call (extend h p.entries) 11 (key "format") (.object 11)
    2 (.normal (.object r.function),extend h p.entries)
  diagnostic : ∀ call, Walk call (extend h p.entries) h.nodes.length o message

theorem reads (p : Program) : Reads p (literal p.entries) := by
  have ready := (stable service).allocate (literal p.entries)
  refine ⟨rfl,rfl,rfl,rfl,fun c => walk c ready.root (h.node_allocate _) (plain _) _,
    ?_,fun c => walk c ready.root (h.node_allocate _) (plain _) _⟩
  intro callback
  exact ⟨_,.parent ready.receiver rfl rfl (.own ready.parent (Object.own_put _ _ _)),.data⟩

theorem evaluation : evaluate fixture.entries = some ⟨order,finish record true⟩ := by kernel_rfl
theorem boundary : record.normalized + 24576000 = (2^53 : Int) * 1000000000 := by kernel_rfl

structure Passed (p : Program) : Prop where
  constructorCall : Intl.Created IntlUnboundMethods.ops (fun _ => IntlBrand.r.holder) .duration
    .omitted IntlBrand.r.ctor service.frame 11 h
  own : Reads p (literal p.entries)
  input : Exact (.number p.x) record.milliseconds ∧ Exact (.number p.y) record.microseconds
  naive : p.naive = some large ∧ isSafeInteger (.number large) = false
  refined : p.refined = some small ∧ isSafeInteger (.number small) = true
  exact : Exact (.number small) (record.normalized.tdiv 1000000000)
  margin : record.normalized + 24576000 = (2^53 : Int) * 1000000000
  formatted : Event h p.entries record true

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have eq : p = fixture := of_decide_eq_true ok
  subst p
  exact ⟨IntlUnboundMethods.installed service,reads _,expanded,⟨truncated,error⟩,⟨adjusted,safe⟩,
    by unfold Exact; kernel_rfl,boundary,
    event (stable service) (called (stable service).root evaluation (by kernel_rfl))⟩

theorem wrong_limit :
    ¬ (∀ (p : Program) n d, p.naive = some n → Event h p.entries d true →
      isSafeInteger (.number n) = true) := by
  intro guess
  have yes := guess fixture large record truncated (verified (p:=fixture) rfl).formatted
  exact Bool.noConfusion (yes.symm.trans error)

end JsProof.Test262.IntlDurationMixed
