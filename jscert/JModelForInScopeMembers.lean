import JModelForInScopeCells
import JModelForInOrderSetup

/-!
Associate each key with a new lexical cell and its own closure. The
heap returned by a property write and the next binding memory both feed
the recursive suffix. Member invocations use the finished store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInScopeMembers
open Test262 Test262.ForInScope
open ForOf.Lexical (Memory Closure Answer num)
open GeneratorMeta (ascii Store)
open Values (Text)
open IsolatedRead

def keys : Job (List Text) :=
  let v := num 1
  let changes : List ForInOrder.Change := [.put (ascii "a") v,.put (ascii "b") v,.put (ascii "c") v]
  (sub (⟨[{}],()⟩ : Store) (ForInOrderSetup.prepare changes)).bind fun out =>
    ForInNames.keys out.2 5

theorem keys_eq : extract keys = three := by
  have sequence : ∀ (xs : List ForInOrder.Change) (h : Store),
      Flow.Linear.store (ForInOrderSetup.prepare xs) h = ForInOrder.applyAll h xs := by
    intro xs h
    induction xs generalizing h with
    | nil => rfl
    | cons x tail ih =>
      rw [ForInOrderSetup.prepare,Flow.Series.compile,Flow.Linear.store_then,
        ForInOrderSetup.changed,ForInOrder.applyAll]
      cases ForInOrder.change h x with
      | none => rfl
      | some t => exact ih t
  unfold keys
  rw [link,box,Flow.Linear.store_effect,sequence]
  have project (xs : Option Store) :
      (xs.map (Prod.mk ()) >>= fun p => extract (ForInNames.keys p.2 5)) =
        (xs >>= fun w => ForInScope.enumerate w 5) := by
    cases xs with
    | none => rfl
    | some w => exact ForInNames.enumerated w 5
  rw [project]
  dsimp only [ForInOrder.applyAll,ForInOrder.change,three]
  rw [ModuleLogic.assoc]
  refine ModuleLogic.transition rfl ?_
  intro t
  rw [ModuleLogic.assoc]
  refine ModuleLogic.transition rfl ?_
  intro u
  rw [ModuleLogic.assoc]
  rfl

abbrev Record := Store × Memory × List Closure

def fillAt (h : Store) (m : Memory) (i : Nat) : List Text → Job Record
  | [] => .done (h,m,[])
  | k::ks =>
    let fresh := m.fresh [] false
    let next := m.bind false (text k)
    (demand (ForInOrder.write h k (.object (i+2)))).bind fun t =>
    (fillAt t next (i+1) ks).bind fun rest =>
      .done (rest.1,rest.2.1,⟨fresh,.returning⟩::rest.2.2)

theorem fill_eq (h : Store) (m : Memory) (i : Nat) (ks : List Text) :
    extract (fillAt h m i ks) = fill h m i ks := by
  induction ks generalizing h m i with
  | nil => rfl
  | cons k ks ih =>
    rw [fillAt,fill]
    dsimp only
    rw [demand_link]
    refine ModuleLogic.transition rfl ?_
    intro t
    rw [link,ih]
    rfl

def inspect : Job (List Answer) :=
  keys.bind fun names =>
  (fillAt receiver {outside := .tdz} 0 names).bind fun group =>
    (demand (call group.1 group.2 "a")).bind fun a =>
    (demand (call group.1 group.2 "b")).bind fun b =>
    (demand (call group.1 group.2 "c")).bind fun c =>
    .done (a ++ b ++ c)

attribute [local congr] ModuleLogic.next ModuleLogic.transition

theorem members_eq : extract inspect = members := by
  simp only [inspect,members,link,asked,keys_eq,fill_eq,finish]
  rfl

end JsProof.JSCert.Registered.ForInScopeMembers
