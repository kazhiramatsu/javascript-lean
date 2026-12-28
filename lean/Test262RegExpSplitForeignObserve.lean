import Test262RegExpSplitForeignCall

/-! Bind the receiver constructor to the foreign function. Require
an ordinary prototype observation of the saved this after the entire
split call, including all dynamic executions, has returned normally. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitForeign
open Objects
open StringScripts (World State getter)
open RegExpMatch (resolve Resolved resolved)
open RegExpSplitSite (assign assigned write wrote onHolder)
open PrimitiveHome (key)

def setup (p : RegExpParts.Literal) (h : World) (f : Closure) : Option (ObjectId × World) := do
  let (c,t) := RegExpCursor.create p.parsed h
  let (fn,u) ← assign c.id t
  let (_,v) ← write (onHolder c.id fn false) u (fun x => some (.object f.fn,(),x))
  return (c.id,v)

def Ready (p : RegExpParts.Literal) (h : World) (f : Closure) (i : ObjectId) (t : World) :=
  ∃ c u fn v w, RegExpCursor.create p.parsed h = (c,u) ∧ c.id = i ∧
    RegExpSplitRealm.holder u = (fn,v) ∧
    Objects.Set getter v i SpeciesConstructor.ctorKey (.object fn) (.object i) 3 (.normal true,w) ∧
    Resolved w (onHolder i fn false).path ∧
    Objects.Set getter w fn StringMatchIterator.species (.object f.fn) (.object fn) 3 (.normal true,t)

theorem ready (ok : setup p h f = some (i,t)) : Ready p h f i t := by
  rw [setup] at ok
  dsimp only at ok
  obtain ⟨⟨fn,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,v⟩,second,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨w,made,set⟩ := assigned first
  obtain ⟨path,d,z,found,wrote⟩ := wrote second
  cases found
  exact ⟨_,_,fn,w,u,rfl,rfl,made,set,path,wrote⟩

def expected (other : Bool) := if other then bObject else 0

def inspect (h : World) (name : String) (other : Bool) : Bool :=
  resolve h methodPath &&
  match StringMutation.read h bGlobal (key name) with
  | some (.object i,_) =>
    match Lineage.direct h i with
    | some (.normal (.object p),_) => resolve h (objectPath other) && decide (p = expected other)
    | _ => false
  | _ => false

def Observed (h : World) (name : String) (other : Bool) :=
  Resolved h methodPath ∧ ∃ i,
    Get getter h bGlobal (key name) (.object bGlobal) 3 (.normal (.object i),h) ∧
    (∀ r : Boxing.Realm State, Lineage.objectGet r h (.object i) =
      some (.normal (.object (expected other)),h)) ∧ Resolved h (objectPath other)

theorem observed (ok : inspect h name other = true) : Observed h name other := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
  split at rest
  next i u found =>
    obtain rfl := RegExpExecReuse.preserved found
    split at rest
    next p t actual =>
      obtain ⟨path,same⟩ := Bool.and_eq_true_iff.mp rest
      have eq := of_decide_eq_true same
      obtain ⟨o,_,pair⟩ := Lineage.direct_iff.mp actual
      have kept := congrArg Prod.snd pair
      change t = _ at kept
      subst p t
      refine ⟨resolved first,i,StringMutation.read_iff.mp found,?_,resolved path⟩
      intro r
      rw [Lineage.object_agrees,Lineage.reflectGet]
      exact actual
    next => cases rest
  next => cases rest

end JsProof.Test262.RegExpSplitForeign
