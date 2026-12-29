import Test262GlobalIdentityCell

/-!
Global identifier lookup and member lookup both reach the global environment's ordinary object. Reserve object 0 for globalThis and 1 for the newly evaluated object literal. The remaining addresses stay abstract and may not collide with those two.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

open GlobalVisibility (Known installed identify table table_contains)

def global := ascii "globalThis"
def variableKey := ascii "globalVariable"

def standardIds (slot : Identity → ObjectId) : Addresses
  | .global => 0
  | other => 2 + slot other

theorem unresolved (ids : Addresses) (absent : identify k = none) (keys : List Text) :
    (table ids keys).own (.string k) = none := by
  induction keys with
  | nil => rfl
  | cons a ks ih =>
    rw [table]
    cases hit : identify a with
    | none => exact ih
    | some s =>
      have ne : k ≠ a := by
        rintro rfl
        cases absent.symm.trans hit
      exact (Object.own_put_other _ (fun eq => ne (Key.string.inj eq)) _).trans ih

def initial (ids : Addresses) (keys : List Text) :=
  table ids (global::keys)

def declared (ids : Addresses) (keys : List Text) :=
  (initial ids keys).put (.string variableKey) (.data .undef true true false)

def start (ids : Addresses) (keys : List Text) := GlobalVisibility.ObjectAt (declared ids keys)

theorem declared_var (ids : Addresses) (keys : List Text) (strict : Bool) :
    TopLevel.Env.declare ⟨initial ids keys,[]⟩ (.script strict) (.string variableKey) .variable =
      some ⟨declared ids keys,[]⟩ ∧
    Own (start ids keys) 0 (.string variableKey) .undef true true false := by
  have empty : (initial ids keys).own (.string variableKey) = none := unresolved ids rfl _
  have live : (initial ids keys).extensible = true := (GlobalVisibility.table_plain _ _).2
  refine ⟨?_,⟨declared ids keys,rfl,Object.own_put _ _ _⟩⟩
  unfold TopLevel.Env.declare
  rw [empty,live]
  rfl

theorem standard_own (ids : Addresses) (entry : identify k = some s)
    (mem : k ∈ global::keys) :
    Own (start ids keys) 0 (.string k) (s.slot.value ids) s.mutable false s.mutable := by
  have ne : k ≠ variableKey := by
    rintro rfl
    have bad : identify variableKey = none := rfl
    cases bad.symm.trans entry
  exact ⟨declared ids keys,rfl,(Object.own_put_other _ (fun eq => ne (Key.string.inj eq)) _).trans
    (table_contains ids mem entry)⟩

def Reads (h : Store) (key : Text) (value : V) :=
  ∀ call, Get call h 0 (.string key) (.object 0) 1 (.normal value,h)

def Same (h : Store) (key : Text) (value : V) :=
  Reads h key value ∧ ∃ i, Reads h global (.object i) ∧
    ∀ call, Get call h i (.string key) (.object i) 1 (.normal value,h)

structure Visible (strict : Bool) (ids : Addresses) (keys : List Text) (t : Store) : Prop where
  self : (TopLevel.Goal.script strict).thisValue 0 = .object 0 ∧
    Same (start ids keys) global (.object 0)
  standard : ∀ k ∈ keys, ∃ s, identify k = some s ∧
    Same (start ids keys) k (s.slot.value ids)
  fresh : (start ids keys).node 1 = none
  write : Wrote ((start ids keys).allocate {}).2 0 (.string variableKey) (.object 1) true false t
  variableRead : Same t variableKey (.object 1)
  allocated : t.node 1 = some {}

theorem visible (slot : Identity → ObjectId) (strict : Bool) (known : Known keys) :
    ∃ t, Visible strict (standardIds slot) keys t := by
  let ids := standardIds slot
  let h := start ids keys
  have globalOwn : Own h 0 (.string global) (.object 0) true false true :=
    standard_own (k:=global) (s:=⟨.global,.reference .global,true⟩) ids rfl (.head _)
  have globalRead : Reads h global (.object 0) := globalOwn.load
  let next := (h.allocate {}).2
  have before : next.node 1 = some {} := rfl
  have globalAfter := globalOwn.preserve {}
  have variable_ := (declared_var ids keys strict).2.preserve {}
  obtain ⟨t,changed⟩ := variable_.store (.object 1)
  have self' := changed.frame _ _ _ _ _ (by decide +kernel) globalAfter
  refine ⟨t,⟨rfl,globalRead,0,globalRead,globalRead⟩,?_,rfl,changed,
    ⟨changed.value.load,0,self'.load,changed.value.load⟩,
    (changed.other 1 (by decide)).trans before⟩
  intro k mem
  obtain ⟨s,hit⟩ := known k mem
  have own := standard_own ids hit (.tail global mem)
  exact ⟨s,hit,own.load,0,globalRead,own.load⟩

end JsProof.Test262.GlobalIdentity
