import ObjectIntlSpeedSetup
import ObjectIntlFormatWorld

/-!
Single-construction projection for each loop body. formatToParts is
an inherited data property. format is an inherited accessor that binds
and memoizes the original NumberFormat receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Sign (Site)
open Format (method formatSlot formatKey)
open Bound (State)
def partsKey := Options.field "formatToParts"
def parent := Format.holder.put partsKey (.data (.object 7) true false true)

def initial (u : UnitName) (w : Width) : State :=
  ⟨[{},{},{},parent,{prototype:=some 0},bag u w,{},{prototype:=some 4},{},{prototype:=some 4}],{}⟩
def fresh (u w) := (Bound.create .number 3 (initial u w)).2
def bound (u w) := (Bound.remember .number 4 10 (fresh u w)).2

def PartsAccess (h : State) :=
  ∀ call, Get call h 10 partsKey (.object 10) 2 (.normal (.object 7),h)

def FormatAccess (h t : State) := ∀ legacy fallback,
  Get (method legacy fallback) h 10 formatKey (.object 10) 2 (.normal (.object 11),t)

theorem partsAccess {h : State} (receiver : h.node 10 = some {prototype:=some 3})
    (holder : h.node 3 = some parent) : PartsAccess h :=
  fun _ => ⟨some ⟨3,.data (.object 7) true false true⟩,.parent receiver rfl rfl
    (.own holder rfl),.data⟩

theorem formatAccess {h t : State} (receiver : h.node 10 = some {prototype:=some 3})
    (holder : h.node 3 = some parent)
    (reply : ∀ legacy fallback, Bound.getter .number 4 legacy fallback (.object 10) h =
      (.normal (.object 11),t)) : FormatAccess h t := by
  intro legacy fallback
  refine ⟨some ⟨3,formatSlot⟩,.parent receiver rfl rfl (.own holder rfl),?_⟩
  rw [← reply legacy fallback]
  exact Read.getter (g:=9)

structure Created (l : Site) (u : UnitName) (w : Width) : Prop where
  locale : Language.Necessary (tag l) ∧ Canonical.normalized (tag l) = tag l
  allocated : (initial u w).node 10 = none
  reads : ∀ call, Digits.Access.Walk call (fresh u w) 5 (bag u w) (Options.names .number)
  slots : Settings u w
  initialized : (fresh u w).extra.instances 10 = some ⟨.number,none⟩
  parts : PartsAccess (fresh u w)
  first : FormatAccess (fresh u w) (bound u w)
  cached : FormatAccess (bound u w) (bound u w)
  capture : (bound u w).extra.captures 11 = some (.number,10)
  again : PartsAccess (bound u w)

theorem created (l u w) : Created l u w :=
  ⟨⟨(requested l).1,(requested l).2.1⟩,rfl,fun c => Digits.Access.walk c rfl rfl
    (Digits.Access.plain _) _,settings _ _,rfl,partsAccess rfl rfl,
    formatAccess rfl rfl (Bound.first rfl 4), formatAccess rfl rfl (Bound.reused rfl 4),
    rfl,partsAccess rfl rfl⟩

end JsProof.Objects.Intl.Speed
