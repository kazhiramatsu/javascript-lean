import Test262ArrayRange

/-! Whole-script verification for the direct Array profile. Any passed
assertion exposes the two actual expression results. A RangeError check
requires a derivation for the operation before the assertion handler. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

def Compared (h : Realm) (a b : Expr) (pred : V → V → Bool) (final : Realm) : Prop :=
  ∃ x y next, a.eval h = some (x,next) ∧ b.eval next = some (y,final) ∧ pred x y = true

theorem compared_iff (h : Realm) (a b : Expr) (pred : V → V → Bool) (final : Realm) :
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
  | .same neg a b => Compared h a b (same neg) final
  | .requireEqual a b _ => Compared h a b strict final
  | .throws action => Range h action final
  | .caught setup action _ expected =>
    expected = true ∧ ∃ next, reset h setup = some next ∧ Range next action final
  | s => step h s = some final

theorem step_iff (h : Realm) (s : Statement) (final : Realm) :
    step h s = some final ↔ Performs h s final := by
  cases s with
  | same | requireEqual => exact compared_iff _ _ _ _ _
  | throws => exact range_iff _
  | caught setup action fallback expected =>
    cases expected with
    | false => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
    | true =>
      change (reset h setup).bind (fun ready => action.range ready) = _ ↔ _
      rw [Assign.bind_some_iff]
      constructor
      · rintro ⟨next,found,result⟩
        exact ⟨rfl,next,found,(range_iff _).mp result⟩
      · rintro ⟨_,next,found,steps⟩
        exact ⟨next,found,(range_iff _).mpr steps⟩
  | _ => rfl

theorem assertion {h final : Realm} {neg : Bool} {a b : Expr}
    (ok : Performs h (.same neg a b) final) :
    ∃ x y next, a.eval h = some (x,next) ∧ b.eval next = some (y,final) ∧
      (if neg then x ≠ y else x = y) := by
  change Compared _ _ _ _ _ at ok
  obtain ⟨x,y,next,left,right,test⟩ := ok
  exact ⟨x,y,next,left,right,(same_iff _ _ _).mp test⟩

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
  ss.any usesArray = true ∧ ss.any asserts = true ∧ ∃ final, Sequence initial ss final

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨call,test⟩,ok⟩
    cases result : execute initial ss with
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

end JsProof.Test262.ArrayScripts
