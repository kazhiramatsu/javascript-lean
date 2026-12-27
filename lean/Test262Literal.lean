import Test262LiteralLaws

/-! Whole-script assertion semantics. A branch ending in a throw can
pass only when the guard is false by strict equality. Each declaration
provides the identity, contents and frame laws for its new array. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.LiteralScripts
open Objects Values

def Compared (h : Realm) (a b : Expression) (pred : V → V → Bool) (final : Realm) : Prop :=
  ∃ x y next, a.eval h = some (x,next) ∧ b.eval next = some (y,final) ∧ pred x y = true

theorem compared_iff (h : Realm) (a b : Expression) (pred : V → V → Bool) (final : Realm) :
    compare h a b pred = some final ↔ Compared h a b pred final := by
  unfold compare
  constructor
  · intro ok
    obtain ⟨⟨x,next⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨y,after⟩,right,test⟩ := Assign.bind_some_iff.mp rest
    dsimp only at test
    split at test
    · next yes =>
      cases test
      exact ⟨x,y,next,left,right,yes⟩
    · cases test
  · rintro ⟨x,y,next,left,right,yes⟩
    refine Assign.bind_some_iff.mpr ⟨_,left,Assign.bind_some_iff.mpr ⟨_,right,?_⟩⟩
    exact ite_eq_left yes

def Performs (h : Realm) (s : Statement) (final : Realm) : Prop :=
  match s with
  | .same neg a b => Compared h a b (ArrayScripts.same neg) final
  | .branch a b _ => Compared h a b ArrayScripts.strict final
  | .prototype k v => prototype h k (.primitive v) = some final
  | .declare name es => ∃ i t, Arrays.Creates factory h es i t ∧
      ArrayScripts.declare t name (.object i) = final
  | .bind name e => ∃ v t, e.eval h = some (v,t) ∧ ArrayScripts.declare t name v = final

theorem step_iff (h : Realm) (s : Statement) (final : Realm) :
    step h s = some final ↔ Performs h s final := by
  cases s with
  | same | branch => exact compared_iff _ _ _ _ _
  | prototype => rfl
  | declare name es =>
    constructor
    · intro done
      rw [step] at done
      obtain ⟨⟨i,t⟩,ok,eq⟩ := Assign.map_some done
      exact ⟨i,t,Arrays.create_iff.mp ok,eq⟩
    · rintro ⟨i,t,created,rfl⟩
      rw [step,Arrays.create_iff.mpr created]
      rfl
  | bind name e =>
    constructor
    · intro done
      rw [step] at done
      obtain ⟨⟨v,t⟩,ok,eq⟩ := Assign.map_some done
      exact ⟨v,t,ok,eq⟩
    · rintro ⟨v,t,ok,rfl⟩
      rw [step,ok]
      rfl

theorem assertion {h final : Realm} {neg : Bool} {a b : Expression}
    (ok : Performs h (.same neg a b) final) :
    ∃ x y next, a.eval h = some (x,next) ∧ b.eval next = some (y,final) ∧
      (if neg then x ≠ y else x = y) := by
  change Compared _ _ _ _ _ at ok
  obtain ⟨x,y,next,left,right,test⟩ := ok
  exact ⟨x,y,next,left,right,(ArrayScripts.same_iff _ _ _).mp test⟩

inductive Sequence : Realm → List Statement → Realm → Prop where
  | done : Sequence h [] h
  | next : Performs h s next → Sequence next tail final → Sequence h (s :: tail) final

theorem execute_iff (h : Realm) (ss : List Statement) (after : Realm) :
    execute h ss = some after ↔ Sequence h ss after := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence h ss final₁) (right : Sequence h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))

def Completes (ss : List Statement) : Prop :=
  ss.any creates = true ∧ ss.any asserts = true ∧ ∃ final, Sequence ArrayScripts.initial ss final

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨call,test⟩,ok⟩
    cases result : execute ArrayScripts.initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨call,test,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨call,test,after,steps⟩
    rw [(execute_iff _ _ _).mpr steps]
    exact ⟨⟨call,test⟩,rfl⟩

def Pass (strictMode : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strictMode effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strictMode : Bool) :
    Pass strictMode (script strictMode src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strictMode,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.LiteralScripts
