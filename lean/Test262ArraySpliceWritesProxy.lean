import Test262ArraySpliceWritesRealm

/-!
GetMethod on the outer handler calls the inner proxy's get trap
with the trap key as its second argument. That body passes the
actual key to Array.prototype.push and returns undefined. The empty
target is re-read after the callback for the proxy get invariant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

def append (h : Memory) (s : Text) : Option Memory := do
  guard (checkedField h journal (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h
    ⟨.ends .push,.object journal,[.primitive (.text s)]⟩ 2 | none
  return t

def Appended (h : Memory) (s : Text) (t : Memory) : Prop :=
  Get IteratorCells.invoke h journal (key "push") (.object journal)
    h.nodes.length (.normal (.object pushId),h) ∧
  ∃ v n, ArrayUpdate.Executes IteratorMutate.edit h
    ⟨.ends .push,.object journal,[.primitive (.text s)]⟩ (.normal v,t) n ∧ n ≤ 2

theorem appended {h t : Memory} {s : Text} (ok : append h s = some t) : Appended h s t := by
  obtain ⟨_,found,rest⟩ := unpack ok
  obtain ⟨⟨out,u⟩,ran,done⟩ := unpack rest
  cases out with
  | normal v => cases done;exact ⟨checked_get (guarded found),v,ArrayUpdate.invoke_iff.mp ran⟩
  | _ => cases done

def innerHooks : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun _ i => if i = inner then .live blank handler else .ordinary
    lookup := fun h owner method =>
      if owner = handler ∧ method = .read ∧ checkedField h owner (key "get") (.object callback) = true
      then (.normal (some callback),h) else (.typeError,h)
    read := fun h fn owner target k receiver =>
      if fn = callback ∧ owner = handler ∧ target = blank ∧ receiver = .object inner then
        match k with
        | .string s => match append h s with
          | some t => (.normal .undef,t)
          | none => (.typeError,h)
        | _ => (.typeError,h)
      else (.typeError,h)}

def trapName : Proxies.Method → Option Text
  | .define => some (ascii "defineProperty")
  | .own => some (ascii "getOwnPropertyDescriptor")
  | .write => some (ascii "set")
  | _ => none

def observe (h : Memory) (s : Text) : Outcome State (Option ObjectId) :=
  match Proxies.get innerHooks IteratorCells.invoke h inner (.string s) (.object inner) with
  | some (.normal (.primitive .undef),t) => (.normal none,t)
  | _ => (.typeError,h)

def api : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun h i =>
      if i = outer then match h.extra.destinations with
        | j::_ => .live j inner
        | [] => .revoked
      else .ordinary
    lookup := fun h owner method =>
      match trapName method with
      | some s => if owner = inner then observe h s else (.typeError,h)
      | none => (.typeError,h)}

theorem inner_result {h : Memory} {s : Text}
    (found : checkedField h handler (key "get") (.object callback) = true) :
    Proxies.get innerHooks IteratorCells.invoke h inner (.string s) (.object inner) =
      Proxies.validate blank (match append h s with
        | some t => (.normal .undef,t)
        | none => (.typeError,h)) (fun o v => Proxies.honorsRead v (o.own (.string s))) := by
  have chosen : innerHooks.lookup h handler .read = (.normal (some callback),h) :=
    ite_eq_left ⟨rfl,rfl,found⟩
  rw [Proxies.get,Proxies.trapped_after_lookup (t:=blank) (handler:=handler) rfl rfl chosen]
  rfl

theorem observed {h t : Memory} {s : Text}
    (ok : observe h s = (.normal none,t)) :
    Get IteratorCells.invoke h handler (key "get") (.object handler)
      h.nodes.length (.normal (.object callback),h) ∧
    Appended h s t ∧ ∃ o, t.node blank = some o ∧
      Proxies.honorsRead .undef (o.own (.string s)) = true := by
  by_cases found : checkedField h handler (key "get") (.object callback) = true
  · rw [observe,inner_result found] at ok
    cases next : append h s with
    | none => rw [next] at ok;cases ok
    | some u =>
      rw [next] at ok
      cases obj : u.node blank with
      | none => simp only [Proxies.validate,Outcome.bind,obj] at ok;cases ok
      | some o =>
        rw [Proxies.validate_normal obj] at ok
        by_cases yes : Proxies.honorsRead .undef (o.own (.string s)) = true
        · rw [Proxies.checked,ite_eq_left yes] at ok
          cases ok
          exact ⟨checked_get found,appended next,o,obj,yes⟩
        · rw [Proxies.checked,ite_eq_right yes] at ok
          cases ok
  · have no : innerHooks.lookup h handler .read = (.typeError,h) :=
      ite_eq_right (fun yes => found yes.2.2)
    have live : innerHooks.link h inner = .live blank handler := rfl
    have base : innerHooks.link h blank = .ordinary := rfl
    simp only [observe,Proxies.get,Proxies.dispatch,live,base,no] at ok
    cases ok

end JsProof.Test262.ArraySpliceWrites
