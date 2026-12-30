import ObjectIntlLegacyMatchSnapshot

/-!
The getter is the only accessor field used by OrdinaryGet. A host
exposing extra setters for the legacy names observes exactly the same
reads as the proposal descriptors. This says nothing about assignment,
reflection or the effects of invoking any of those setters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LegacyMatch.Setter
open RegExpLegacyAccess
variable {S : Type} {h : World S}

theorem ordinary {home base fuel : Nat} {n : Name} {setter : Option ObjectId}
    {en conf : Bool} (cast : Convert S) (receiver : Value)
    (found : search h base n.key fuel =
      some (some ⟨home,.accessor (some n.getter) setter en conf⟩)) :
    Get (call home cast) h base n.key receiver fuel (read home n receiver h) := by
  rw [get_iff,get,found]
  change some (call home cast n.getter receiver [] h) = _
  rw [getter_call]

abbrev Overrides := Name → Option ObjectId

def owner (setters : Overrides) : Object :=
  ⟨none,true,RegExpLegacyAccess.table.map fun n =>
    (n.key,.accessor (some n.getter) (setters n) false true)⟩

theorem reference : owner Name.setter = constructor none := rfl

theorem named (setters : Overrides) (n : Name) :
    (owner setters).own n.key = some (.accessor (some n.getter) (setters n) false true) := by
  cases n with
  | field f b => cases f <;> cases b <;> rfl
  | capture d => cases d <;> rfl

def alter (setters : Overrides) (h : World S) := h.setNode 0 (owner setters)

theorem live (setters : Overrides) {o : Object} (present : h.node 0 = some o)
    (empty : ∀ k, h.extra.slots k = some []) (cast : Convert S) (p : Property) :
    Read (alter setters h) cast 0 p := by
  have at0 : (alter setters h).node 0 = some (owner setters) :=
    Heap.node_setNode present _
  cases p with
  | none => exact ⟨none,.missing at0 rfl rfl,.absent⟩
  | some n =>
    have search0 : search (alter setters h) 0 n.key 1 =
        some (some ⟨0,.accessor (some n.getter) (setters n) false true⟩) := by
      rw [search,at0]
      dsimp only
      rw [named]
    have result := ordinary (n:=n) cast (.object 0) search0
    have hit : (alter setters h).extra.slots n.slot = some [] := empty _
    rw [RegExpLegacyAccess.read,ite_eq_left rfl,hit] at result
    exact result

theorem matched (ok : Ready h) (setters : Overrides) (cast : Convert S) (ps) :
    Equal (alter setters h) cast ps := by
  have at1 : (alter setters h).node 1 = some snapshot :=
    (Heap.node_setNode_other h (by decide : 1 ≠ 0) _).trans ok.record
  induction ps with
  | nil => exact .done
  | cons p ps ih =>
    exact .step (live setters ok.owner ok.reset cast p)
      ⟨_,.own at1 (recorded p),.data⟩ ih

theorem saving {o : Object} (null : o.prototype = none) (openForWrites : o.extensible = true)
    {ps} (allowed : writable o ps = true) (setters : Overrides) (cast : Convert S) (s : S) :
    Saved cast (alter setters (entry s o)) ps (alter setters (entry s (save o ps))) := by
  induction ps generalizing o with
  | nil => exact .done
  | cons p ps ih =>
    rw [writable,Bool.and_eq_true] at allowed
    have unused : o.own (key p) = none := by
      cases eq : o.own (key p) with
      | none => rfl
      | some _ => rw [eq] at allowed;cases allowed.1
    let next := o.put (key p) (.fresh (answer p))
    have here : (alter setters (entry s o)).node 1 = some o := rfl
    have step : (alter setters (entry s o)).setNode 1 next = alter setters (entry s next) := rfl
    have root : (entry s o).node 0 = some (constructor none) := rfl
    refine .step (live setters root (fun _ => rfl) cast p) ?_
      (ih (o:=next) null openForWrites allowed.2)
    rw [← step]
    exact ⟨none,.missing here unused null,.absent (.create here unused openForWrites)⟩

theorem savedAll (setters : Overrides) (s : S) (cast : Convert S) :
    Saved cast (alter setters (entry s {})) labels (alter setters (initial s)) := by
  have ok := saving rfl rfl fresh setters cast s
  rw [finished] at ok
  exact ok

end JsProof.Objects.Intl.LegacyMatch.Setter
