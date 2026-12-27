import Test262StringEditionReadV

/-! A common heap witnesses both editions. The earlier call allocates
a wrapper and a fresh Test262Error. The later dispatch returns to the
built-in algorithm on the exact heap preceding the operation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
open Objects
open Strings.Protocol (Method Input Primitive Executed)
open StringScripts (World)
open Values (Datum Text)

structure Call where
  method : Method
  subject : Text
  pattern : Datum
  extra : Datum := .undef
  deriving Repr, Lean.ToExpr

def Call.input (a : Call) : Input :=
  ⟨a.method,.primitive (.text a.subject),.primitive a.pattern,.primitive a.extra⟩

def compatible (p : Setup) (a : Call) :=
  p.target.accepts a.pattern && supported a.pattern &&
    decide (p.selector = identifierOf a.method.hook) && Strings.allowed a.subject

def Different (p : Setup) (h : World) (a : Call) :=
  let i := a.input
  let op := ops p
  Listed a.method ∧ Text.Representable a.subject ∧
  p.property = Strings.Protocol.key op i ∧
  ∃ j t, Inherited p h a.pattern j t ∧
    t.node t.nodes.length = none ∧
    (t.allocate (error p.message)).2.node t.nodes.length = some (error p.message) ∧
    Executed .es2025 op i h (.throwValue (.object t.nodes.length),(t.allocate (error p.message)).2) ∧
    Executed .tc39_3009 op i h (.normal none,h) ∧
    Strings.Protocol.run .es2025 op i h ≠ Strings.Protocol.run .tc39_3009 op i h

theorem different (own : Own p h) (ok : compatible p a = true) : Different p h a := by
  rw [compatible,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨kind,valid⟩,hook⟩,small⟩ := ok
  have same : p.property = Strings.Protocol.key (ops p) a.input := by
    rw [Setup.property,hook];rfl
  obtain ⟨j,t,through,bad⟩ := inherited own kind valid
  refine ⟨listed _,Strings.allowed_iff.mp small,same,j,t,through,t.allocate_fresh (error p.message),
    t.node_allocate _,?_⟩
  rw [same] at bad
  exact Strings.Protocol.primitive_change (ops:=ops p) (a:=a.input)
    rfl (fun _ impossible => by cases impossible) (family kind).2 bad

theorem skip (a : Call) (p : Setup) (h : World) :
    Executed .tc39_3009 (ops p) a.input h (.normal none,h) :=
  Strings.Protocol.run_iff.mp (Strings.Protocol.later (a:=a.input) rfl
    (fun _ impossible => by cases impossible) (ops p) h)

end JsProof.Test262.StringEdition
