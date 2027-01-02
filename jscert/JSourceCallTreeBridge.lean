import JSourceCallTreeResult

/-!
Compare the complete expression against both Flow machines and the
executable evaluator. Each normal run retains all call records, updates
the allocation counter and preserves every earlier object and binding.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

theorem compiled (a : parse text = some q) : compile text = some (expression q) :=
  compile_iff.mpr ⟨q,a,rfl⟩

theorem selected (a : parse text = some q) (code : compile text = some e) : e = expression q :=
  Option.some.inj (code.symm.trans (compiled a))

theorem actual (cfg : Input) (entry : Nested.Entry st cx n x)
    (parsed : parse text = some q) (code : compile text = some e) :
    ∃ post, Nested.ReturnsAt cfg st cx e post (value x q) ∧
      Evaluated cfg st cx n q x post := by
  rw [selected parsed code]
  obtain ⟨post,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  exact ⟨post,h.returns,h⟩

theorem outcome (entry : Nested.Entry st cx n x)
    (parsed : parse text = some q) (code : compile text = some e)
    (ran : Runs cfg st cx e after y) :
    y = value x q ∧ Evaluated cfg st cx n q x after := by
  rw [selected parsed code] at ran
  obtain ⟨post,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  obtain ⟨rfl,rfl⟩ := (h.iff _ _).mp ran
  exact ⟨rfl,h⟩

def Matches (cfg : Input) (st : St) (cx : Ctx) (e : E .t_expr)
    (s t : Flow.World) (out : Flow.Reply) :=
  ∃ post y, Runs cfg st cx e post y ∧ out = .ok y ∧ t = s

theorem flow_iff (cfg : Input) (entry : Nested.Entry st cx n x)
    (parsed : parse text = some q) (code : compile text = some e)
    (checked : Bool) (s t : Flow.World) (out : Flow.Reply) :
    Flow.Runs (Pipeline.machine (terms q) checked) (program q x) s out t ↔
      Matches cfg st cx e s t out := by
  rw [runs_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨post,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
    rw [selected parsed code]
    exact ⟨post,_,h.ran,rfl,rfl⟩
  · rintro ⟨post,y,run,rfl,rfl⟩
    exact ⟨congrArg Except.ok (outcome entry parsed code run).1,rfl⟩

theorem executable (cfg : Input) (entry : Nested.Entry st cx n x)
    (parsed : parse text = some q) (code : compile text = some e) (s : Flow.World) :
    ∃ k, ∀ fuel ≥ k, ∀ out t, Flow.run (Flow.expand (moduleFor q)) fuel (program q x) s =
      .done out t ↔ Matches cfg st cx e s t out := by
  obtain ⟨k,large⟩ := (execute q x s false).complete
  refine ⟨k,fun fuel bound out t => ?_⟩
  have eq : Flow.run (Flow.expand (moduleFor q)) fuel (program q x) s =
    .done (.ok (value x q)) s := large fuel bound
  rw [eq,← flow_iff cfg entry parsed code false,runs_iff]
  exact ⟨fun h => Flow.Attempt.done.inj h.symm,fun ⟨a,b⟩ => by rw [a,b]⟩

theorem object_input (entry : Nested.Entry st cx n x)
    (parsed : parse text = some q) (code : compile text = some e)
    (ran : Runs cfg st cx e after (.object i)) :
    x = .object i ∧ IsObj (getObj st.val (loc i)) ∧ getObj after.val (loc i) = getObj st.val (loc i) := by
  obtain ⟨valueEq,done⟩ := outcome entry parsed code ran
  rw [normal] at valueEq
  have initial : x = .object i := by
    cases h : form q <;> rw [h] at valueEq
    · cases valueEq
    · next f =>
      cases f with
      | keep => exact valueEq.symm
      | constant => cases valueEq
      | clear =>
        change _ = (if Flow.truth x then Flow.flag false else x) at valueEq
        split at valueEq
        · cases valueEq
        · exact valueEq.symm
  have input := entry.argument
  rw [initial] at input
  have live : IsObj (getObj st.val (loc i)) := by
    cases input with
    | object h => exact h
    | primitive h => cases h
  exact ⟨initial,live,done.prior.1 _ live⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.compiled
#print axioms JsProof.JSCert.Source.CallTree.selected
#print axioms JsProof.JSCert.Source.CallTree.actual
#print axioms JsProof.JSCert.Source.CallTree.outcome
#print axioms JsProof.JSCert.Source.CallTree.flow_iff
#print axioms JsProof.JSCert.Source.CallTree.executable
#print axioms JsProof.JSCert.Source.CallTree.object_input
