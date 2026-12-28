import Test262DateOrderHooks

/-!
The initial realm contains a single prototype for every date method.
Fresh object identities keep each valueOf closure attached to the
binding that introduced it, including when another binding is installed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateOrder
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable.Example (table)
open DateRealm (Holds Created)
open DateBrand (argument closure)

variable {w t : World Nat} {env : Scope} {ds : List Binding}

theorem created : Created table.realm initial .invalid date born := by
  have pre := (DateTable.Example.ready (0 : Nat)).base
  obtain ⟨fresh,node,slot,pres⟩ := World.pushed initial (DateRealm.plain table.realm) (some .invalid)
  exact ⟨pre.instantiable,IntrinsicOwn.HasSlot.read pre.ctor,fresh,rfl,⟨node,slot,trivial⟩,pres⟩

theorem prepared (g : Claim) : born.extendsHeap (prepare g) := by
  cases g with
  | count => exact born.refl
  | items => exact (World.pushed born _ none).2.2.2

structure Installed (ds : List Binding) (w : World Nat) (env : Scope) (t : World Nat) : Prop where
  kept : w.extendsHeap t
  order : env.map Handle.source = ds
  entries : ∀ b ∈ env, DateHook.Hook table t b.obj b.fn

theorem installed (clean : DateHook.Clean table w) (ok : install ds w = (env,t)) :
    Installed ds w env t := by
  induction ds generalizing w env with
  | nil =>
    cases ok
    exact ⟨World.refl _,rfl,fun _ h => nomatch h⟩
  | cons b ds ih =>
    let f := w.heap.nodes.length
    let u := w.push (closure table.realm) none
    let a := u.push (argument table.realm f) none
    obtain ⟨_,fn,_,pre⟩ := World.pushed w (closure table.realm) none
    obtain ⟨_,node,_,mid⟩ := World.pushed u (argument table.realm f) none
    have ext := World.append pre mid
    rw [install] at ok
    cases h : install ds a with
    | mk bs z =>
      change (⟨b,u.heap.nodes.length,f⟩::(install ds a).1,(install ds a).2) = _ at ok
      rw [h] at ok
      cases ok
      obtain ⟨kept,order,entries⟩ := ih (clean.keep ext) h
      have all := World.append ext kept
      refine ⟨all,?_,?_⟩
      · exact congrArg (List.cons b) order
      intro x member
      cases member with
      | head =>
        exact ⟨clean.keep all,(kept.2 _ _ node).1,((World.append mid kept).2 _ _ fn).1⟩
      | tail _ tail => exact entries x tail

theorem ready {g : Claim} (ok : install ds (prepare g) = (env,t)) :
    Installed ds (prepare g) env t ∧ DateTable.Ready table t ∧
    Holds table.realm t date .invalid ∧ t.heap.extra = 0 := by
  have clean : DateHook.Clean table initial := ⟨{},rfl,rfl,rfl⟩
  have pre := World.append created.extendsOld (prepared g)
  have result := installed (clean.keep pre) ok
  have all := World.append pre result.kept
  obtain ⟨node,slot⟩ := (World.append (prepared g) result.kept).2 _ _ created.holds.node
  exact ⟨result,(DateTable.Example.ready (0 : Nat)).preserved all,
    ⟨node,slot.trans created.holds.slot,trivial⟩,all.1⟩

end JsProof.Test262.DateOrder
