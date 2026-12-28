import Test262RegExpOverrideArguments

/-! Original-source selection is tied to the same fresh id that
passed IsRegExp. The new and call forms both use the explicit flag
value. Nothing observes an overridden public flags property. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOverride
open Objects
open StringScripts (World)
open StringFlags (Realm original)
open RegExpModifier (Source createRx Entered ctorName)
open RegExpMatch (Lookup)
open RegExpCopy (operations native identified)
open RegExpKind (initial)
open RegExpDispatch (Mode text)
open RegExpInvalid (harnessName)
open StringMatchIterator (ctor)
open RegExpConstructor (protoKey)

structure Program where
  inner : Source
  mode : Mode
  arg : Argument
  deriving Repr, Lean.ToExpr

structure Invocation where
  i : ObjectId
  realm : Realm
  value : Objects.Value
  heap : World

def setup (x : Program) (i : ObjectId) (r : Realm) : Invocation :=
  let (f,h) := evaluate r.heap x.arg
  ⟨i,r,f,h⟩

def prepare (x : Program) : Option Invocation := do
  let (_,i,r) ← createRx initial x.inner
  let a := setup x i r
  if native a.heap i && Strings.allowed x.inner.x.pattern then some a else none

def operationsFor (x : Program) (a : Invocation) :=
  operations a.realm.scope a.i x.inner.x.pattern

structure Prepared (x : Program) (a : Invocation) : Prop where
  harness : harnessName.Read initial.heap
  named : ctorName.Read initial.heap
  constructed : ∃ p, Entered initial x.inner p a.i a.realm
  argument : StringScripts.simple (simple x.arg) a.realm.heap = some (a.value,a.heap)
  explicit : a.value ≠ Objects.Value.undef
  inherited : RegExpDispatch.Ran (operationsFor x a) (original a.realm.scope) x.mode a.heap
    a.i a.value (.normal (.prepare (text x.inner.x.pattern) a.value),a.heap)
  parent : Get (operationsFor x a).getter a.heap ctor protoKey (.object ctor) 3
    (.normal (.object StringFlags.prototype),a.heap)
  sized : Strings.allowed x.inner.x.pattern = true

theorem prepared (ok : prepare x = some a) : Prepared x a := by
  obtain ⟨⟨p,i,r⟩,entered,rest⟩ := Assign.bind_some_iff.mp ok
  change (if native (setup x i r).heap i && Strings.allowed x.inner.x.pattern then
    some (setup x i r) else none) = some a at rest
  split at rest
  next good =>
    cases rest
    obtain ⟨yes,size⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨made,explicit,keep⟩ := evaluated r.heap x.arg
    have inner := RegExpModifier.entered entered
    have root := keep ctor ((initial.heap.node ctor).getD {}) (inner.frame _ _ rfl)
    refine ⟨harnessName.read rfl,ctorName.read rfl,⟨p,inner⟩,made,explicit,?_,?_,size⟩
    · have src : (operations r.scope i x.inner.x.pattern).original i = some x.inner.x.pattern := by
        change (if i = i then some x.inner.x.pattern else none) = _
        rw [ite_eq_left rfl]
      exact RegExpDispatch.override (identified yes r.scope) src explicit _ _
    · exact ⟨_,.own (n := 2) root (d := .data (.object StringFlags.prototype) false false false)
        rfl,.data⟩
  next => cases rest

end JsProof.Test262.RegExpOverride
