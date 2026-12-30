import Test262StringBoundGlobalBind

/-! A fresh global has a writable inherited method. The assignment
inside the try block succeeds. The newly created own slot must be
read back and compared to the original method before entering the
guarded call. A skipped assertion cannot discharge the proof. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

def inherited : Found := ⟨0,.data standard true false true⟩
def installedMethod : Found := ⟨globalId,.fresh standard⟩
def eqReads := (Lookup.mk globalId objectText standard) :: owners

def assign (h : World) : Option World := do
  guard (decide (search h globalId objectText 3 = some (some inherited)))
  guard (RegExpMatch.resolve h owners)
  let (.normal true,t) ← Objects.set getter h globalId objectText standard global 3 | none
  guard (decide (search t globalId objectText 3 = some (some installedMethod)))
  guard (RegExpMatch.resolve t eqReads)
  return t

def Entered (h t : World) :=
  Search h globalId objectText 3 (some inherited) ∧ Resolved h owners ∧
    Objects.Set getter h globalId objectText standard global 3 (.normal true,t) ∧
    Search t globalId objectText 3 (some installedMethod) ∧ Resolved t eqReads

theorem entered (ok : assign h = some t) : Entered h t := by
  obtain ⟨_,source,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,rhs,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,put,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨_,own,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,recheck,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨search_iff.mpr (of_decide_eq_true (GeneratorMeta.guarded source)),
      resolved (GeneratorMeta.guarded rhs),set_iff.mpr put,
      search_iff.mpr (of_decide_eq_true (GeneratorMeta.guarded own)),
      resolved (GeneratorMeta.guarded recheck)⟩
  next => cases rest

end JsProof.Test262.StringBoundGlobal
