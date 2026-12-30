import Test262StringGuardRealm
import ObjectStringCreation
import ObjectKeys

/-! ECMA-262 §22.1.3 and Annex B.2.2 enabled, in a fresh realm
without further extensions. The empty String exotic has no character
properties. Internal identity is shared by the two trim aliases. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringThisFailure
open Objects
open Values (Text Number)
open StringScripts (World State proto getter)
open PrimitiveHome (key)

inductive Slot where
  | width
  | construct
  | member (index : Nat)
  deriving Repr, Lean.ToExpr

abbrev Row := Key × Slot

def standard : List String :=
  ((Properties.standard "String").filter fun m =>
    m.owner == ["String","prototype"]).map Properties.Method.key

def legacy := ["substr","anchor","big","blink","bold","fixed","fontcolor",
  "fontsize","italics","link","small","strike","sub","sup"]

def entries : Nat → List String → List Row
  | _,[] => []
  | i,s::ss => (key s,.member i) :: entries (i+1) ss

def iterator : Key := .symbol Symbols.Constant.iterator.id

def names : List Row :=
  [(key "length",.width),(key "constructor",.construct)] ++
  entries 0 (standard ++ legacy) ++
  [(key "trimLeft",.member 10),(key "trimRight",.member 9)]

def surface : List Row := names ++ [(iterator,.member 48)]

theorem counts :
    standard.length = 34 ∧ legacy.length = 14 ∧ names.length = 52 ∧
    surface.length = 53 := ⟨rfl,rfl,rfl,rfl⟩

def Slot.value : Slot → Objects.Value
  | .width => .primitive (.number (Number.ofNat 0))
  | .construct => .object 5
  | .member i => .object (6+i)

def Slot.desc (a : Slot) : Descriptor :=
  let method := match a with | .width => false | _ => true
  .data a.value method false method

def install (rows : List Row) : Object :=
  proto 0 (rows.map fun row => (row.1,row.2.desc))

def prototype := install surface

def distinct : List Key → Bool
  | [] => true
  | k::ks => !(ks.any fun x => decide (x = k)) && distinct ks

theorem unique (ok : distinct ks = true) : List.Nodup ks := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨absent,other⟩ := Bool.and_eq_true_iff.mp ok
    refine List.nodup_cons.mpr ⟨?_,ih other⟩
    intro mem
    have found : ks.any (fun x => decide (x = k)) = true := by
      clear ih other ok absent
      induction mem with
      | head => rw [List.any_cons,decide_eq_true rfl]; rfl
      | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]
    rw [found] at absent
    cases absent

theorem pristine : prototype.Unique := unique rfl

theorem aliases :
    prototype.own (key "trimLeft") = prototype.own (key "trimStart") ∧
    prototype.own (key "trimRight") = prototype.own (key "trimEnd") ∧
    prototype.own (key "toSource") = none := ⟨rfl,rfl,rfl⟩

def valid : Key → Slot → Bool
  | k,.width => decide (k = key "length")
  | k,.construct => decide (k = key "constructor")
  | k,.member i => decide (k ≠ key "constructor" ∧ i ≤ 48)

theorem valid_all :
    surface.all (fun r => valid r.1 r.2) = true := rfl

theorem ordered : prototype.ownKeys = prototype.creationOrder := rfl

theorem installed {k : Key} (listed : k ∈ prototype.ownKeys) :
    ∃ a, valid k a = true ∧ prototype.own k = some a.desc := by
  suffices prove : ∀ rows : List Row, rows.all (fun r => valid r.1 r.2) = true →
      k ∈ (install rows).creationOrder →
      ∃ a, valid k a = true ∧ (install rows).own k = some a.desc from
    prove surface valid_all (ordered ▸ listed)
  intro rows
  induction rows with
  | nil => intro _ no; cases no
  | cons row rest ih =>
    intro all yes
    obtain ⟨first,others⟩ := Bool.and_eq_true_iff.mp all
    have step : (install (row :: rest)).own k =
        if k = row.1 then some row.2.desc else (install rest).own k := rfl
    by_cases eq : k = row.1
    · exact ⟨row.2,eq.symm ▸ first,step.trans (ite_eq_left eq)⟩
    ·
      change k ∈ row.1 :: (install rest).creationOrder at yes
      obtain ⟨a,good,hit⟩ := ih others ((List.mem_cons.mp yes).resolve_left eq)
      exact ⟨a,good,step.trans ((ite_eq_right eq).trans hit)⟩

end JsProof.Test262.StringThisFailure
