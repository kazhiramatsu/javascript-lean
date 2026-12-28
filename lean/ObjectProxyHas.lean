import ObjectProxyDispatch
import ObjectToDescriptor
import ObjectRules
import ObjectAssignPlan
import ObjectOutcomeTrace

/-!
ECMA-262 2025 §10.5.7. A single proxy over a target with ordinary
HasProperty, GetOwnProperty and IsExtensible. Look up has afresh and
retain the selected target and handler across user code. Missing and
abrupt method results are distinct. A truthy trap result skips every
post-trap query. Nested proxy dispatch is outside this operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Proxies.Presence
open Values

variable {S : Type}

structure Hooks (S : Type) where
  link : Heap S → ObjectId → Link
  method : Heap S → ObjectId → Option (Outcome S (Option ObjectId))
  call : Heap S → ObjectId → Value → List Value → Option (Outcome S Value)

def keyValue : Key → Value
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def direct (h : Heap S) (i : ObjectId) (k : Key) : Option (Outcome S Bool) :=
  (search h i k h.nodes.length).map fun hit => (.normal hit.isSome,h)

def settle (target : ObjectId) (k : Key) (v : Value) (h : Heap S) :
    Option (Outcome S Bool) := do
  if Properties.truthy v then return (.normal true,h)
  let o ← h.node target
  checked (honorsOwn o k none) h false

def route (hooks : Hooks S) (target handler : ObjectId) (k : Key) :
    Option ObjectId → Heap S → Option (Outcome S Bool)
  | none,h => direct h target k
  | some trap,h => Outcome.after
      (hooks.call h trap (.object handler) [.object target,keyValue k]) (settle target k)

def run (hooks : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) : Option (Outcome S Bool) :=
  match hooks.link h i with
  | .ordinary => direct h i k
  | .revoked => some (.typeError,h)
  | .live target handler =>
    if hooks.link h target = .ordinary then
      Outcome.after (hooks.method h handler) (route hooks target handler k)
    else none

def Found (h : Heap S) (i : ObjectId) (k : Key) (out : Outcome S Bool) : Prop :=
  ∃ hit, Search h i k h.nodes.length hit ∧ out = (.normal hit.isSome,h)

inductive Settled (target : ObjectId) (k : Key) (v : Value) (h : Heap S) :
    Outcome S Bool → Prop where
  | yes : Properties.truthy v = true → Settled target k v h (.normal true,h)
  | no : Properties.truthy v = false → h.node target = some o → honorsOwn o k none = true →
      Settled target k v h (.normal false,h)
  | invalid : Properties.truthy v = false → h.node target = some o → honorsOwn o k none = false →
      Settled target k v h (.typeError,h)

def Routed (hooks : Hooks S) (target handler : ObjectId) (k : Key) :
    Option ObjectId → Heap S → Outcome S Bool → Prop
  | none,h => Found h target k
  | some trap,h =>
    Outcome.Then (hooks.call h trap (.object handler) [.object target,keyValue k]) (Settled target k)

def Executed (hooks : Hooks S) (h : Heap S) (i : ObjectId) (k : Key) (out : Outcome S Bool) : Prop :=
  match hooks.link h i with
  | .ordinary => Found h i k out
  | .revoked => out = (.typeError,h)
  | .live target handler =>
    hooks.link h target = .ordinary ∧
    Outcome.Then (hooks.method h handler) (Routed hooks target handler k) out

variable {hooks : Hooks S} {h : Heap S} {i target handler : ObjectId} {k : Key}
  {v : Value} {out : Outcome S Bool} {trap : Option ObjectId}

theorem direct_iff : direct h i k = some out ↔ Found h i k out := by
  constructor
  · intro ok
    obtain ⟨_,hit,eq⟩ := Assign.map_some ok
    exact ⟨_,search_iff.mpr hit,eq.symm⟩
  · rintro ⟨_,hit,rfl⟩
    rw [direct,search_iff.mp hit];rfl

theorem settle_iff : settle target k v h = some out ↔ Settled target k v h out := by
  constructor
  · intro ok
    rw [settle] at ok
    split at ok
    · next yes => cases ok;exact .yes yes
    next no =>
      obtain ⟨o,hit,last⟩ := Assign.bind_some_iff.mp ok
      change checked _ _ _ = _ at last
      cases report : honorsOwn o k none <;> rw [report] at last <;> cases last
      · exact .invalid (Bool.eq_false_iff.mpr no) hit report
      · exact .no (Bool.eq_false_iff.mpr no) hit report
  · intro step
    cases step with
    | yes hit => rw [settle,hit];rfl
    | no no hit yes | invalid no hit yes =>
      rw [settle,no]
      dsimp only [Bool.false_eq_true,ite_false,Bind.bind,Option.bind]
      rw [hit]
      dsimp only
      rw [yes];rfl

theorem route_iff :
    route hooks target handler k trap h = some out ↔ Routed hooks target handler k trap h out := by
  cases trap with
  | none => exact direct_iff
  | some => exact Outcome.then_iff fun _ _ => settle_iff

theorem run_iff : run hooks h i k = some out ↔ Executed hooks h i k out := by
  unfold run Executed
  cases link : hooks.link h i with
  | ordinary => exact direct_iff
  | revoked =>
    constructor
    · intro ok;cases ok;rfl
    · intro ok;cases ok;rfl
  | live t receiver =>
    dsimp only
    by_cases ordinary : hooks.link h t = .ordinary
    · rw [ite_eq_left ordinary,and_iff_right ordinary]
      exact Outcome.then_iff fun _ _ => route_iff
    · rw [ite_eq_right ordinary]
      constructor
      · intro impossible;cases impossible
      · intro hit;exact False.elim (ordinary hit.1)

end JsProof.Objects.Proxies.Presence
