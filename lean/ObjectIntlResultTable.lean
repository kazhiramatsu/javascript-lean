import ObjectEnumerateFirst
import ValueDomain
import ObjectIntlConstruction

/-!
Resolved options are fresh ordinary objects. A row with a defined slot
creates a data property, preserving table order for all ordinary names.
Read the resulting names through Object.getOwnPropertyNames. No values
or locale-dependent strings need to be fixed for this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ResultTable
open Values (Text checked_all)
open Enumerate (stringsOf spelling)
abbrev Names := List Text
abbrev Payload := Text → Value

def distinct : Names → Bool
  | [] => true
  | a :: rest => rest.all (fun b => decide (a ≠ b)) && distinct rest

def regular (ks : Names) := ks.all fun k => decide (Key.rank (.string k) = 4294967295)

structure Good (ks : Names) : Prop where
  unique : ks.Nodup
  ordinary : ∀ k ∈ ks, Key.rank (.string k) = 4294967295
  fits : ks.length ≤ Arrays.maxLength

variable {ks : Names}

theorem unique (ok : distinct ks = true) : ks.Nodup := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    rw [distinct,Bool.and_eq_true,checked_all] at ok
    refine List.nodup_cons.mpr ⟨?_,ih ok.2⟩
    intro bad
    exact of_decide_eq_true (ok.1 k bad) rfl

def allowed (ks : Names) := distinct ks && regular ks && decide (ks.length ≤ Arrays.maxLength)

theorem admitted (ok : allowed ks = true) : Good ks := by
  rw [allowed,Bool.and_eq_true,Bool.and_eq_true,regular,checked_all] at ok
  exact ⟨unique ok.1.1,fun k mem => of_decide_eq_true (ok.1.2 k mem),of_decide_eq_true ok.2⟩

theorem Good.filter (ok : Good ks) (f : Text → Bool) : Good (ks.filter f) := by
  refine ⟨ok.unique.filter f,?_,Nat.le_trans (List.length_filter_le ..) ok.fits⟩
  exact fun k mem => ok.ordinary _ (List.mem_filter.mp mem).1

def write (fill : Payload) : Object → Names → Object
  | o,[] => o
  | o,k::rest => write fill (o.put (.string k) (.fresh (fill k))) rest

def result (fill : Payload) (ks : Names) := write fill { prototype := some 0 } ks

theorem created (fill : Payload) (o : Object) (u : ks.Nodup)
    (absent : ∀ k ∈ ks, o.own (.string k) = none) :
    (write fill o ks).creationOrder = o.creationOrder ++ ks.map Key.string := by
  induction ks generalizing o with
  | nil => exact (List.append_nil _).symm
  | cons k ks ih =>
    obtain ⟨fresh,later⟩ := List.nodup_cons.mp u
    rw [write,ih _ later,Object.creationOrder_put,absent k (.head _)]
    · exact List.append_assoc _ [Key.string k] (ks.map Key.string)
    intro x mem
    have ne : Key.string x ≠ Key.string k := fun e => fresh (Key.string.inj e ▸ mem)
    rw [Object.own_put_other _ ne,absent x (.tail _ mem)]

theorem ordered (ordinary : ∀ k ∈ ks, Key.rank (.string k) = 4294967295) :
    (ks.map Key.string).Pairwise (fun a b => a.rank ≤ b.rank) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    have tail : ∀ x ∈ ks, Key.rank (.string x) = 4294967295 :=
      fun x m => ordinary _ (.tail _ m)
    refine .cons ?_ (ih tail)
    rw [ordinary _ (.head _)]
    intro x mem
    clear ordinary ih
    induction ks with
    | nil => cases mem
    | cons y ys ih =>
      cases mem with
      | head => exact Nat.le_of_eq (tail y (.head _)).symm
      | tail _ m => exact ih (fun t mt => tail _ (.tail _ mt)) m

theorem Good.keys (ok : Good ks) (fill : Payload) :
    (result fill ks).ownKeys = ks.map Key.string := by
  have eq : (result fill ks).creationOrder = ks.map Key.string :=
    created fill {prototype:=some 0} ok.unique (fun _ _ => rfl)
  exact (Object.ownKeys_of_ordered _ (eq.symm ▸ ordered ok.ordinary)).trans eq

theorem Good.projected (ok : Good ks) (fill : Payload) :
    stringsOf true (result fill ks) = ks.map spelling := by
  rw [stringsOf,ok.keys]
  change (ks.map Key.string).filterMap Enumerate.onlyNames = _
  clear ok
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,List.filterMap_cons,List.map_cons]
    exact congrArg (List.cons (spelling k)) ih

theorem Good.names {S : Type} {h : Heap S} {i : ObjectId} {fill : Payload}
    (ok : Good ks) (receiver : h.node i = some (result fill ks))
    (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) :
    ∃ out j, Enumerate.Enumerates (Enumerate.ordinary factory call box) h .names (.object i) out ∧
      out.result = .normal j ∧ Enumerate.Created factory h (ks.map spelling) j out.heap := by
  have small : (stringsOf true (result fill ks)).length ≤ Arrays.maxLength := by
    rw [ok.projected,List.length_map]; exact ok.fits
  obtain ⟨out,j,ran,done,made⟩ := Enumerate.names_created receiver small factory call box
  rw [ok.projected] at made
  exact ⟨out,j,ran,done,made⟩

end JsProof.Objects.Intl.ResultTable
