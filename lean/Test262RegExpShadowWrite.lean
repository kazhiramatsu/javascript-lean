import Test262RegExpShadowRealm

/-! Allocate a fresh object literal and assign .groups. An optional
subsequent Object.getPrototypeOf(target.groups) update resolves both
operands again before writing to the observed prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Text)
open StringScripts (World getter)
open RegExpTemplate (text)
open RegExpMatchReject (put written)
open RegExpMatch (resolve Resolved resolved)
open RegExpResult (Builder start literal Literal built)
open RegExpUnit (groupsKey)

structure Install where
  fields : List (Key × Text)
  inherited : Option (Key × Text)
  deriving Lean.ToExpr

def field : Builder Text := fun x v => some (.fresh (text v),x)

inductive Target where
  | shared
  | result (id : ObjectId)

def Target.id : Target → ObjectId
  | .shared => RegExpSteps.ops.arrayPrototype
  | .result i => i

def Target.path : Target → List RegExpMatch.Lookup
  | .shared => arrayPath
  | .result _ => []

def extend (b : Target) (h : World) : Option (Key × Text) → Option World
  | none => some h
  | some (k,s) => do
    if resolve h (objectPath ++ b.path) then
      let j ← ref b.id h
      let (.normal (.object parent),u) ← Lineage.objectGet RegExpKind.boxing h (.object j) | none
      put u parent k (text s)
    else none

inductive Extended (b : Target) (h : World) : Option (Key × Text) → World → Prop where
  | skip : Extended b h none h
  | add : Resolved h (objectPath ++ b.path) → Group b.id j h →
      Lineage.objectGet RegExpKind.boxing h (.object j) = some (.normal (.object parent),u) →
      Objects.Set getter u parent k (text s) (.object parent) 3 (.normal true,t) →
      Extended b h (some (k,s)) t

theorem extended (ok : extend b h item = some t) : Extended b h item t := by
  cases item with
  | none => cases ok;exact .skip
  | some item =>
    obtain ⟨k,s⟩ := item
    rw [extend] at ok
    split at ok
    next yes =>
      obtain ⟨j,group,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,parent,last⟩ := Assign.bind_some_iff.mp more
      split at last
      next => exact .add (resolved yes) (reference group) parent (written last)
      next => cases last
    next => cases ok

def install (b : Target) (h : World) (p : Install) : Option World := do
  if resolve h b.path then
    let (j,x) ← literal field (start h) p.fields
    let u ← put x.heap b.id groupsKey (.object j)
    extend b u p.inherited
  else none

def Installed (b : Target) (h : World) (p : Install) (t : World) :=
  Resolved h b.path ∧ ∃ j x u, Literal field (start h) p.fields j x ∧
    Objects.Set getter x.heap b.id groupsKey (.object j) (.object b.id) 3 (.normal true,u) ∧
    Extended b u p.inherited t

theorem installed (ok : install b h p = some t) : Installed b h p t := by
  rw [install] at ok
  split at ok
  next yes =>
    obtain ⟨⟨j,x⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,set,last⟩ := Assign.bind_some_iff.mp rest
    exact ⟨resolved yes,j,x,u,built made,written set,extended last⟩
  next => cases ok

def clear (h : World) :=
  if resolve h (arrayPath ++ [RegExpIndexView.absentName]) then
    put h Target.shared.id groupsKey .undef
  else none

def Cleared (h t : World) :=
  Resolved h (arrayPath ++ [RegExpIndexView.absentName]) ∧
    Objects.Set getter h Target.shared.id groupsKey .undef (.object Target.shared.id) 3 (.normal true,t)

theorem cleared (ok : clear h = some t) : Cleared h t := by
  rw [clear] at ok
  split at ok
  next yes => exact ⟨resolved yes,written ok⟩
  next => cases ok

end JsProof.Test262.RegExpShadow
