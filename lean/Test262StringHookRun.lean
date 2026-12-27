import Test262StringHookDispatch

/-! Successful observations expose the same captured identities and
argument slots as the hook body. Throwing cases resolve the constructor
of the actual abrupt value through the Test262Error prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringHook
open Objects
open StringScripts (World getter proto)
open PrimitiveHome (key)

def errorPrototype := proto 0 [(key "constructor",BoxedBrand.link 5)]

def Threw (h : World) (r : Strings.Protocol.Result StringScripts.State) :=
  let i := h.nodes.length
  h.node i = none ∧ r.1 = .throwValue (.object i) ∧
    Get getter r.2 i (key "constructor") (.object i) 3 (.normal (.object 5),r.2)

theorem threw {h : World} (hit : h.node 6 = some errorPrototype) : Threw h (error h) := by
  have parent := Heap.allocate_preserves hit (proto 6)
  obtain ⟨_,fresh,node⟩ := fresh_error h
  exact ⟨fresh,rfl,some ⟨6,BoxedBrand.link 5⟩,.parent node rfl rfl (.own parent rfl),.data⟩

def Observed (p : Program) (h : World) (r : Strings.Protocol.Result StringScripts.State) : Prop :=
  match p.body with
  | .record x =>
    r.1 = Completion.normal (some sentinel) ∧ sentinel ≠ target ∧
      Captured h target p.input.actuals r.2 ∧ r.2.extra.count "call" = 1 ∧
      p.input.actuals.length = x.length ∧ p.input.actuals = x.values.map Objects.Value.primitive ∧
      ∀ n, x.count = some n → r.2.extra.count "call" = n
  | _ => Threw h r

theorem correct {h : World} (start : h.extra.count "call" = 0) (hit : h.node 6 = some errorPrototype)
    (ok : agrees p h = true) : Observed p h (outcome p h) := by
  unfold agrees at ok
  unfold Observed outcome
  cases mode : p.body with
  | record x =>
    rw [mode] at ok
    obtain ⟨ran,len,vals,count⟩ := observed ok
    have one := ran.2.1
    rw [start] at one
    exact ⟨rfl,fun eq => (by cases eq),ran,one,len,vals,count⟩
  | _ => exact threw hit

def check (p : Program) : Bool :=
  match prepare p with
  | some h => decide (h.node 6 = some errorPrototype) && agrees p h
  | none => false

def Verified (p : Program) : Prop :=
  ∃ h, StringEdition.Listed p.method ∧ Ready p h ∧
    Get getter h 23 (property p.method) target 3 (lookupResult h p.body) ∧
    (∀ edition, Strings.Protocol.Executed edition (ops p.body) p.input h (outcome p h)) ∧
    Observed p h (outcome p h)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next h ready =>
    obtain ⟨ok,hit⟩ := (Bool.and_eq_true ..).mp ok
    have done := prepared ready
    exact ⟨h,StringEdition.listed _,done,lookup done.2.1,dispatched done,
      correct done.2.2.1 (of_decide_eq_true ok) hit⟩
  next => cases ok

end JsProof.Test262.StringHook
