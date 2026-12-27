import Test262WithScopeTailPermute
import Test262WithScopeTailObserve

/-!
The checked postcondition may not inspect the final key. Every visible
partial lookup must extend to each complete final state. We quantify
even over arbitrary final values of the iteration variable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
def Refines (a b : Lookup) : Prop := ∀ x v, a x = some v → b x = some v

theorem any_iff {v : Option α} {test : α → Bool} :
    v.any test = true ↔ ∃ x, v = some x ∧ test x = true := by
  cases v with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some v =>
    constructor
    · intro h; exact ⟨_,rfl,h⟩
    · rintro ⟨_,h,ok⟩; cases h; exact ok

variable {a b : Lookup} {s : World} {p : Plan} {ws : Writes}
  {obs : Stmt} {e f : WithScope.Atom}

theorem value_stable (refs : Refines a b) {v}
    (got : value s a e = some v) : value s b e = some v := by
  cases e with
  | literal => exact got
  | name x | self x => exact refs _ _ got
  | field x k =>
    obtain ⟨o,hit,got⟩ := unpack got
    exact repack (refs x o hit) got

theorem comparison_stable {test} (refs : Refines a b)
    (ok : compare s a e f test = true) : compare s b e f test = true := by
  obtain ⟨x,hx,ok⟩ := any_iff.mp ok
  obtain ⟨y,hy,ok⟩ := any_iff.mp ok
  exact any_iff.mpr ⟨x,value_stable refs hx,any_iff.mpr ⟨y,value_stable refs hy,ok⟩⟩

theorem observations_stable (refs : Refines a b)
    (ok : observe s a obs = true) : observe s b obs = true := by
  induction obs <;> try cases ok
  case seq left right ih jh =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
    exact (Bool.and_eq_true _ _).mpr ⟨ih l,jh r⟩
  case same => exact comparison_stable refs ok
  case failIf => exact comparison_stable refs ok

theorem reads_stable {more : Writes} (agree : ∀ x, latest ws x = latest more x)
    (last : V) : Refines (p.lookup ws none) (p.lookup more (some last)) := by
  intro x v old
  rw [Plan.lookup] at old ⊢
  cases h : p.ctx.index == x <;> rw [h] at old
  · rw [← agree]; exact old
  · cases old

theorem Plan.all_orders (ok : p.check = true) {order : List String}
    (permitted : Schedule p.keys order) :
    ∃ writes, p.ctx.compile order = some writes ∧
      ∀ last : V, p.verdict writes (some last) = true := by
  obtain ⟨canonical,done,h⟩ := any_iff.mp ok
  obtain ⟨coherent,verified⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨actual,run⟩ := transferable done fun x hx => (permitted.occurs x).mp hx
  have same := order_independent done run permitted coherent
  exact ⟨actual,run,fun last => observations_stable (reads_stable same last) verified⟩
end JsProof.Test262.WithScopeTail
