import Test262Descriptor

/-! A callback of assert.throws stops at its first abrupt completion.
A failed partial operation retains the heap at that point. A missing
evaluation rule is distinct from a throw of the expected kind. Catch
handlers below run only after the required TypeError. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFlow
open DescriptorScripts (Store V Action Statement perform Sequence)
open Objects (Completion)

def matchesError (range : Bool) (h : Store) : Objects.Completion V → Bool
  | .typeError => !range
  | .throwValue (.object i) => range && h.extra.rangeErrors.contains i
  | _ => false

theorem expected_iff {range : Bool} {h : Store} {r : Objects.Completion V} :
    matchesError range h r = true ↔
      (range = false ∧ r = .typeError) ∨
      (range = true ∧ ∃ i, r = .throwValue (.object i) ∧ h.extra.rangeErrors.contains i = true) := by
  constructor
  · intro ok
    cases r with
    | normal => cases ok
    | typeError => exact .inl ⟨(Bool.not_eq_true' _).mp ok,rfl⟩
    | throwValue v =>
      cases v with
      | object i =>
        obtain ⟨tag,valid⟩ := Bool.and_eq_true_iff.mp ok
        exact .inr ⟨tag,i,rfl,valid⟩
      | _ => cases ok
  · rintro (⟨rfl,rfl⟩|⟨rfl,i,rfl,valid⟩)
    · rfl
    · exact Bool.and_eq_true_iff.mpr ⟨rfl,valid⟩

inductive First (strict range : Bool) : Store → List Action → Store → Prop where
  | next : perform strict h a = some (.normal v,u) → u.extra.invalid = false →
      First strict range u tail t → First strict range h (a :: tail) t
  | stop : perform strict h a = some (r,t) → t.extra.invalid = false →
      matchesError range t r = true → First strict range h (a :: tail) t

def callback (strict range : Bool) (h : Store) : List Action → Option Store
  | [] => none
  | a :: tail => do
    let (r,u) ← perform strict h a
    guard (!u.extra.invalid)
    if matchesError range u r then return u
    let .normal _ := r | none
    callback strict range u tail

variable {strict range helper : Bool} {h t : Store} {actions : List Action}

theorem callback_iff :
    callback strict range h actions = some t ↔ First strict range h actions t := by
  induction actions generalizing h with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons a tail ih =>
    rw [callback]
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,exec,after⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨valid,rest⟩ := DescriptorScripts.guard_then.mp after
      have clean := Bool.not_eq_true' _ |>.mp valid
      cases abrupt : matchesError range u r with
      | true =>
        rw [ite_eq_left abrupt] at rest
        cases rest
        exact .stop exec clean abrupt
      | false =>
        rw [ite_eq_right (by rw [abrupt];decide)] at rest
        cases r with
        | normal => exact .next exec clean (ih.mp rest)
        | typeError | throwValue => cases rest
    · intro yes
      cases yes with
      | next exec clean tail =>
        rw [exec]
        exact DescriptorScripts.guard_then.mpr ⟨by rw [clean];rfl,ih.mpr tail⟩
      | stop exec clean hit =>
        rw [exec]
        exact DescriptorScripts.guard_then.mpr ⟨by rw [clean];rfl,by rw [ite_eq_left hit];rfl⟩

theorem error_cuts_tail {a : Action} {r : Objects.Completion V}
    (exec : perform strict h a = some (r,t)) (valid : t.extra.invalid = false)
    (thrown : matchesError range t r = true) (tail : List Action) :
    callback strict range h (a :: tail) = some t :=
  callback_iff.mpr (.stop exec valid thrown)

theorem normal_does_not_pass {a : Action} {v : V} {u : Store}
    (exec : perform strict h a = some (.normal v,u))
    (first : First strict range h [a] t) : False := by
  cases first with
  | next _ _ tail => cases tail
  | stop bad _ hit => rw [exec] at bad;cases bad;cases hit

def handler (strict helper : Bool) (h : Store) (a : Action) (p : List Statement) : Option Store := do
  let u ← callback strict false h [a]
  DescriptorScripts.run strict helper u p

theorem handler_iff {a : Action} {p : List Statement} :
    handler strict helper h a p = some t ↔
      ∃ u, perform strict h a = some (.typeError,u) ∧ u.extra.invalid = false ∧
        Sequence strict helper u p t := by
  rw [handler,Option.bind_eq_bind,Objects.Assign.bind_some_iff]
  constructor
  · rintro ⟨u,first,rest⟩
    cases callback_iff.mp first with
    | next _ _ tail => cases tail
    | stop hit valid abrupt =>
      rcases expected_iff.mp abrupt with ⟨_,rfl⟩ | ⟨no,_⟩
      · exact ⟨_,hit,valid,DescriptorScripts.run_iff.mp rest⟩
      · cases no
  · rintro ⟨u,thrown,valid,ran⟩
    exact ⟨u,error_cuts_tail thrown valid rfl [],DescriptorScripts.run_iff.mpr ran⟩

end JsProof.Test262.DescriptorFlow
