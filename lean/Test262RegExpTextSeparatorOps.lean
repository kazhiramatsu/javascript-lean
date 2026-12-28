import Test262RegExpTextSeparatorSite

/-! The built-in species keeps the original source. The matcher
recognized by RegExpExec must carry exactly the designated pattern
and sticky flags on the fresh identity returned by construction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpTextSeparator
open Objects
open StringScripts (World State getter)
open Values (Text)
open StringFlags (Realm create)
open RegExpContext (Literal)
open Objects.RegExpContext (Rule)
open StringMatchIterator (ctor builtinExec)
open RegExpMatchAll (Matcher)
open Objects.RegExpContext.Entry (dispatch)

def intrinsic (scope : StringFlags.Scope) (i : ObjectId) (x : Source) :
    RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps scope i none with
    original := fun j => if i = j then some x.pattern else none
    accepts := fun body flags => decide (body = x.pattern ∧ flags = x.cloneFlags)}

def build (scope : StringFlags.Scope) (x : Source) : RegExpMatch.Construct :=
  fun h c i f =>
    if c = ctor then RegExpConstructor.run (intrinsic scope i x) h i f else none

theorem internal (scope : StringFlags.Scope) (i : ObjectId) (x : Source) (b : Bool) (h : World) :
    RegExpConstructor.Selected (intrinsic scope i x) i b h
      (.normal (.primitive (.text x.pattern)),h) := by
  apply RegExpConstructor.branded _ b h
  simp only [intrinsic,ite_true]

theorem built :
    build scope x h c i f = some out ↔
      c = ctor ∧ RegExpConstructor.Built (intrinsic scope i x) h i f out := by
  rw [build]
  split
  next yes => rw [and_iff_right yes,RegExpConstructor.run_iff]
  next no =>
    constructor
    · intro eq;cases eq
    · intro bad;exact False.elim (no bad.1)

def slots (x : Source) (p : Literal) (m : Matcher) (i : ObjectId) : Option Rule :=
  if i = m.id ∧ m.pattern = some x.pattern ∧ m.flags = some x.cloneFlags
  then some (clone x p) else none

def exec (x : Source) (p : Literal) (m : Matcher) :=
  dispatch RegExpSteps.ops (slots x p m) builtinExec

def ops (scope : StringFlags.Scope) (x : Source) (p : Literal) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations scope none (build scope x),exec x p,
    RegExpSteps.ops.arrayPrototype,RegExpParts.budget,512⟩

def ready (x : Source) (i : ObjectId) := RegExpConstructor.ready i x.pattern x.cloneFlags

theorem slot (x : Source) (p : Literal) (i : ObjectId) :
    slots x p (ready x i) i = some (clone x p) :=
  ite_eq_left ⟨rfl,rfl,rfl⟩

theorem sticky_exec (lookup : RegExpExec.Read (exec x p (ready x i)) h i RegExpExec.execKey
    (.normal (.object builtinExec),t)) :
    RegExpExec.Executes (exec x p (ready x i)) h i s out ↔
      Objects.RegExpContext.Executed RegExpSteps.ops (clone x p) t i s out :=
  Objects.RegExpContext.Entry.executes lookup (slot x p i)

theorem original_flags (p : Literal) (x : Source) (r : Realm)
    (made : Created x h p i r) :
    StringFlags.original r.scope i = some x.flags ∧
    ∀ s m j, slots x p m j = some s → j = m.id ∧ s.sticky = true := by
  refine ⟨made.brand,?_⟩
  intro s m j same
  unfold slots at same
  split at same
  next good => cases same;exact ⟨good.1,rfl⟩
  next => cases same

end JsProof.Test262.RegExpTextSeparator
