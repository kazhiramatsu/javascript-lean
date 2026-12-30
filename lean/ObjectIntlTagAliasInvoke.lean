import ObjectIntlTagOrderRun

/-!
Specialize CanonicalizeLocaleList to an unboxed String and a partial
resolver. An unsupported resolver result never authorizes an exception.
Successful and failing invocations both include the temporary singleton,
LengthOfArrayLike, HasProperty, Get and primitive ToString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagAlias
open Values (Text)
open ArrayCallback.Dense (buffer data base)
open Locales (text present)
open Canonical (plain produce)
open Outcome (after)

inductive Verdict where
  | name (tag : Text)
  | range
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Resolver := Text → Option Verdict

variable {S : Type}
def singleton (p : ObjectId) (h : Heap S) (s : Text) :=
  (h.allocate (buffer (some p) [text s])).2

def finish (p q : ObjectId) (h : Heap S) : Verdict → Option (Outcome S Value)
  | .range => some (Intl.LocaleEntry.range q h)
  | .name tag => produce p (Canonical.add [] tag) h

def invoke (resolve : Resolver) (call : Calls S) (ops : Strings.Ops S)
    (h : Heap S) (p q : ObjectId) (s : Text) : Option (Outcome S Value) :=
  let i := h.nodes.length
  let t := singleton p h s
  after ((base call).get t i Assign.lengthKey) fun size a =>
    after (Strings.toNumber ops a size) fun len b => do
      guard (ArraySearch.toLength (ArraySearch.truncate len) = 1)
      after ((base call).has b i (Assign.indexKey 0)) fun yes c => do
        guard yes
        after ((base call).get c i (Assign.indexKey 0)) fun value d =>
          after (Canonical.render (plain call ops p q) d value) fun raw e => do
            finish p q e (← resolve raw)

def response (p q : ObjectId) (h : Heap S) : Verdict → Outcome S Value
  | .range => Intl.LocaleEntry.range q h
  | .name name => Canonical.normal p h [name]

def Invoked (resolve : Resolver) (s : Text) (verdict : Verdict) : Prop :=
  ∀ {S : Type} (call : Calls S) (ops : Strings.Ops S) (h : Heap S) p q,
    invoke resolve call ops h p q s = some (response p q (singleton p h s) verdict) ∧
    h.node h.nodes.length = none ∧
    (singleton p h s).node (singleton p h s).nodes.length = none

theorem evaluated (resolve : Resolver) (call : Calls S) (ops : Strings.Ops S)
    (h : Heap S) (p q : ObjectId) {s : Text} (valid : Strings.allowed s = true) :
    invoke resolve call ops h p q s = (resolve s).bind (finish p q (singleton p h s)) := by
  let t := singleton p h s
  have node : t.node h.nodes.length = some (buffer (some p) [text s]) :=
    Heap.node_allocate h _
  have len := (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue 1)
    (w:=true) (e:=false) (c:=false) rfl).2
  have access := present call node (by change 1 ≤ Arrays.maxLength;decide)
    (k:=0) (by change 0 < 1;decide) (v:=text s) rfl
  have rendered : Canonical.render (plain call ops p q) t (text s) = some (.normal s,t) := by
    have literal : ops.codec.asText (text s) = some (.normal s) := by
      change (if Strings.allowed s then some (Completion.normal s) else none) = _
      rw [valid]; rfl
    exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp (by rfl)) literal)
  rw [invoke]
  dsimp only
  rw [len]
  change after ((base call).has t h.nodes.length (Assign.indexKey 0)) _ = _
  rw [access.has]
  change after ((base call).get t h.nodes.length (Assign.indexKey 0)) _ = _
  rw [access.get]
  change after (Canonical.render (plain call ops p q) t (text s)) _ = _
  rw [rendered]
  rfl

theorem invoked {resolve : Resolver} {s verdict} (valid : Strings.allowed s = true)
    (resolved : resolve s = some verdict) : Invoked resolve s verdict := by
  intro S call ops h p q
  refine ⟨?_,Heap.allocate_fresh h {},Heap.allocate_fresh _ {}⟩
  rw [evaluated _ _ _ _ _ _ valid,resolved]
  cases verdict with
  | range => rfl
  | name n => exact ((TagOrder.one n).created (singleton p h s) p).returned

end JsProof.Objects.Intl.TagAlias
