import Test262IntrinsicIntegritySyntax

/-!
ECMA-262 (2025) §§20.1.2.16–18 and 7.3.16. TestIntegrityLevel stops
after an affirmative [[IsExtensible]]. This lemma quantifies over arbitrary
methods for the later operations and keeps the heap returned by that first check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicIntegrity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Integrity

def API.exec {S : Type} (ops : Ops S) (h : Heap S) (v : V) : API → Option (Outcome S V)
  | .extensible =>
    match v with
    | .object i => (ops.extensible h i).map (Outcome.map flag)
    | _ => some (.normal (flag false),h)
  | .sealed => Integrity.apply ops h v (.check .sealed)
  | .frozen => Integrity.apply ops h v (.check .frozen)

variable {S : Type} {ops : Ops S} {h t : Heap S} {i : ObjectId}

theorem stop (positive : ops.extensible h i = some (.normal true,t)) (api : API) :
    api.exec ops h (.object i) = some (.normal (flag (api.answer true)),t) := by
  cases api with
  | extensible => rw [API.exec,positive]; rfl
  | sealed | frozen => rw [API.exec,Integrity.apply,extensible_stops positive]; rfl

theorem no_traversal (positive : ops.extensible h i = some (.normal true,t)) (level : Level) :
    Runs ops h i (.check level) (.normal false,t) :=
  run_iff.mp (extensible_stops positive level)

theorem no_traversal_unique {out} (positive : ops.extensible h i = some (.normal true,t))
    {level : Level} (trace : Runs ops h i (.check level) out) : out = (.normal false,t) :=
  trace.unique (no_traversal positive level)

theorem primitive (ops : Ops S) (h : Heap S) (api : API) (v : Datum) :
    api.exec ops h (.primitive v) = some (.normal (flag (api.answer false)),h) := by
  cases api <;> rfl

theorem symbol (ops : Ops S) (h : Heap S) (api : API) (id : SymbolId) :
    api.exec ops h (.symbol id) = some (.normal (flag (api.answer false)),h) := by
  cases api <;> rfl

def Open (h : Heap S) (i : ObjectId) : Prop :=
  ∃ o, h.node i = some o ∧ o.extensible = true

theorem Open.extensible (yes : Open h i) :
    ordinary.extensible h i = some (.normal true,h) := by
  obtain ⟨o,node,yes⟩ := yes
  dsimp only [ordinary]
  rw [node]
  change some (Completion.normal o.extensible,h) = _
  rw [yes]

theorem Open.executed (yes : Open h i) (api : API) :
    api.exec ordinary h (.object i) = some (.normal (flag (api.answer true)),h) :=
  stop yes.extensible api

-- An actual Prepare/Execute path uses the standard read rules, including
-- the second lookup of constructor on Function.prototype in the inherited case.
inductive Resolved (h : Heap S) (gl : ObjectId) : Subject → V → Prop where
  | global : Resolved h gl .global (.object gl)
  | intrinsic : IntrinsicOwn.Reads h gl (key x) (.object target) →
      Resolved h gl (.intrinsic x) (.object target)
  | prototype : IntrinsicOwn.Reads h gl (key x) (.object base) →
      IntrinsicOwn.Reads h base (key "prototype") (.object target) →
      Resolved h gl (.prototype x) (.object target)
  | functionCtor : IntrinsicOwn.Reads h gl (key "Function") (.object target) →
      (∀ call, Get call h target (key "constructor") (.object target) 2 (.normal (.object target),h)) →
      Resolved h gl .functionCtor (.object target)
  | scalar : Resolved h gl (.scalar d) (.primitive d)

def Live (h : Heap S) : V → Prop
  | .object i => Open h i
  | _ => True

theorem Resolved.executed {gl site v} (path : Resolved h gl site v) (ready : Live h v) (api : API) :
    api.exec ordinary h v = some (.normal (flag (api.answer site.isObject)),h) := by
  cases path with
  | scalar => exact primitive ordinary h api _
  | _ => exact Open.executed ready api

theorem inherited {fn proto : Object} {parent : ObjectId}
    (child : h.node i = some fn) (miss : fn.own (key "constructor") = none)
    (link : fn.prototype = some parent) (node : h.node parent = some proto)
    (own : proto.own (key "constructor") = some (.data (.object i) true false true)) :
    ∀ call, Get call h i (key "constructor") (.object i) 2 (.normal (.object i),h) :=
  fun _ => ⟨_,Search.parent child miss link (Search.own node own),Objects.Read.data⟩
end JsProof.Test262.IntrinsicIntegrity
