import ObjectIntlCanonicalEffect

/-!
The second element is a non-enumerable accessor installed using
Object.defineProperty. Its exception occurs after a successful first
visit. No partial result array can escape.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical.Getter
open Values (Text)
open Effect (Memory ordinary log fail getter failure pair)
open Locales (text)
open Assign (indexKey lengthKey)

def original (a : Text) := Effect.start ordinary (text a)
def installed (a : Text) :=
  (original a).setNode 3 ((pair (text a)).put (indexKey 1) getter)
def options := Effect.ops failure Effect.inert

def first (a : Text) := log (installed a) .length
def next (a : Text) := log (log (first a) (.has 0)) (.read 0)
def tested (a : Text) := log (next a) (.has 1)
def reading (a : Text) := log (tested a) (.read 1)
def invoked (a : Text) := log (reading a) (.call 6 (.object 3) [])
def final (a : Text) := ((invoked a).allocate {prototype:=some 8}).2

theorem defined (a : Text) : Effect.accessor (original a) (indexKey 1) =
    some (.normal (.object 3),installed a) := by rfl

structure Raised (a : Text) : Prop where
  declared : Effect.accessor (original a) (indexKey 1) = some (.normal (.object 3),installed a)
  getter : Get failure (reading a) 3 (indexKey 1) (.object 3) 2 (.throwValue (.object 9),final a)
  distinct : (reading a).node 9 = none
  marker : (final a).node 9 = some {prototype:=some 8}
  traversed : Traversed options 3 (installed a) (.throwValue (.object 9),final a)
  result : ∀ self, run options (installed a) self (.object 3) = some (.throwValue (.object 9),final a)
  order : (final a).extra = [.length,.has 0,.read 0,.has 1,.read 1,.call 6 (.object 3) []]

theorem raised {a normalized} (ok : canonical a = some normalized) : Raised a := by
  have length : options.indexed.get (installed a) 3 lengthKey =
      some (.normal (ArrayCallback.indexValue 2),first a) := by rfl
  have visit : Checks options 3 0 [] (first a) (.normal (add [] normalized),next a) := by
    refine .normal (a:=true) (t:=log (first a) (.has 0)) rfl ?_
    change Gets options 3 0 [] (log (first a) (.has 0)) _
    exact .normal (a:=text a) (t:=next a) rfl (.normal (primitive _ ok) (.addTag ok (accepted ok)))
  have get : Get failure (reading a) 3 (indexKey 1) (.object 3) 2 (.throwValue (.object 9),final a) :=
    get_iff.mpr rfl
  have abrupt : Checks options 3 1 (add [] normalized) (next a) (.throwValue (.object 9),final a) := by
    refine .normal (a:=true) (t:=tested a) rfl ?_
    exact Outcome.Follows.thrown (get_iff.mp get)
  have path : Traversed options 3 (installed a) (.throwValue (.object 9),final a) := by
    apply Effect.two length
    rw [Visited]
    refine .normal visit ?_
    rw [Visited]
    exact .thrown abrupt
  exact ⟨defined _,get,rfl,rfl,path,Effect.thrown rfl path,rfl⟩

end JsProof.Objects.Intl.Canonical.Getter
