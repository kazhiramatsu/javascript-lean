import Test262RegExpSplitRealm
import Test262RegExpMatchCustom

/-! Resolve a constructor property or a named holder before resolving
Symbol.species. The right-hand side may allocate fresh objects.
A successful assignment certifies a Set on the selected holder. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitSite
open Objects
open StringScripts (World getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpMatchReject (speciesKey put written)
open StringMatchIterator (species)
open SpeciesConstructor (ctorKey)

structure Place where
  «owner» : ObjectId
  key : Key
  path : List Lookup

def onReceiver (i : ObjectId) : Place := ⟨i,ctorKey,[]⟩

def onHolder (i fn : ObjectId) (named : Bool) : Place :=
  ⟨fn,species,if named then speciesKey else ⟨i,ctorKey,.object fn⟩ :: speciesKey⟩

def write (p : Place) (h : World) (eval : World → Option (Objects.Value × α × World)) :
    Option (α × World) := do
  if resolve h p.path then
    let (v,x,t) ← eval h
    return (x,← put t p.owner p.key v)
  else none

def Written (p : Place) (h : World) (eval : World → Option (Objects.Value × α × World))
    (x : α) (t : World) :=
  Resolved h p.path ∧ ∃ v u, eval h = some (v,x,u) ∧
    Objects.Set getter u p.owner p.key v (.object p.owner) 3 (.normal true,t)

theorem wrote (hit : write p h eval = some (x,t)) : Written p h eval x t := by
  rw [write] at hit
  split at hit
  next yes =>
    obtain ⟨⟨v,y,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨w,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨resolved yes,v,u,ran,written set⟩
  next => cases hit

def assign (i : ObjectId) (h : World) : Option (ObjectId × World) :=
  write (onReceiver i) h fun t =>
    let (fn,u) := RegExpSplitRealm.holder t
    some (.object fn,fn,u)

theorem assigned (ok : assign i h = some (fn,t)) :
    ∃ u, RegExpSplitRealm.holder h = (fn,u) ∧
      Objects.Set getter u i ctorKey (.object fn) (.object i) 3 (.normal true,t) := by
  obtain ⟨_,v,u,built,set⟩ := wrote ok
  dsimp only at built
  cases built
  exact ⟨_,rfl,set⟩

def install (i fn : ObjectId) (h : World) : Option (ObjectId × World) :=
  write (onHolder i fn false) h fun t =>
    let (j,u) := RegExpMatch.closure t
    some (.object j,j,u)

theorem installed (ok : install i fn h = some (j,t)) :
    Resolved h (onHolder i fn false).path ∧
    ∃ u, RegExpMatch.closure h = (j,u) ∧
      Objects.Set getter u fn species (.object j) (.object fn) 3 (.normal true,t) := by
  obtain ⟨found,v,u,built,set⟩ := wrote ok
  dsimp only at built
  cases built
  exact ⟨found,_,rfl,set⟩

end JsProof.Test262.RegExpSplitSite
