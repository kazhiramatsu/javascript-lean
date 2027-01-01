import FlowClassSymbolRealmRead

/-! Resolve both operands independently before SameValue. The left and
    right members may have different names, kinds or realm identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.SymbolRealm.RealmFlow
open Objects Symbols
open BigIntMethod (Origin Visits)
open PrimitiveHome (key address)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine)

def compare (call : Calls Unit) (stmt : Statement) : Code Unit :=
  (member .current call stmt.left).bind fun a =>
  (member .foreign call stmt.right).bind fun b =>
  insist (decide (Properties.same a b = stmt.equal)) (.done ())

theorem compare_effect (call stmt) :
    effect (compare call stmt) world = if stmt.check then some ((),world) else none := by
  rw [compare,sequence,member_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,member_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,Statement.check]
  exact (show ∀ b : Bool, effect (insist b (.done ())) world =
    if b then some ((),world) else none from by intro b; cases b <;> rfl) stmt.check

theorem checked {stmt : Statement} : stmt.check = true ↔ stmt.Holds := by
  refine ⟨holds _,fun h => ?_⟩
  rw [Statement.check,decide_eq_true_eq]
  have agree := h.2.2
  rw [← Properties.same_iff] at agree
  exact Bool.eq_iff_iff.mpr agree

def Executed (call : Calls Unit) (p : Program) (s t : Heap Unit) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (compare call) p) s)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {call p t} :
    Executed call p world t ↔ Visits Statement.Holds p ∧ t = world := by
  rw [Executed,Flow.VM.execution_iff]
  induction p with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨.nil,rfl⟩
    · rintro ⟨_,rfl⟩; exact .done
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,first,tail⟩
      rw [Flow.Linear.runs_iff,compare_effect] at first
      cases e : x.check with
      | true =>
        rw [e,ite_eq_left rfl] at first
        cases first
        exact ⟨.cons (checked.mp e) (ih.mp tail).1,(ih.mp tail).2⟩
      | false => rw [e] at first; cases first
    · rintro ⟨seen,eq⟩
      cases seen with
      | cons head tail =>
        refine ⟨world,?_,ih.mpr ⟨tail,eq⟩⟩
        rw [Flow.Linear.runs_iff,compare_effect,checked.mpr head,ite_eq_left rfl]

theorem append {call xs ys h t} :
    Executed call (xs ++ ys) h t ↔ ∃ s, Executed call xs h s ∧ Executed call ys s t :=
  Flow.Series.trace_append

theorem verified_iff {p} : (∀ call, Executed call p world world) ↔ Verified p := by
  constructor
  · intro ok
    exact ⟨PrimitiveHome.distinct _ _,binding,
      (executed_iff.mp (ok (fun _ _ _ h => (.typeError,h)))).1⟩
  · intro valid call
    exact executed_iff.mpr ⟨valid.assertions,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ ∀ call, Executed call p world world

theorem pass_iff {strict effective} :
    Pass strict effective ↔ SymbolRealm.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lex,r,ok⟩
    exact ⟨a,b,ts,p,lex,r,verified_iff.mp ok⟩
  · rintro ⟨a,b,ts,p,lex,r,ok⟩
    exact ⟨a,b,ts,p,lex,r,verified_iff.mpr ok⟩

end JsProof.Test262.SymbolRealm.RealmFlow
