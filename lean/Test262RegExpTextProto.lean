import Test262RegExpTextHook

/-! Invert normal symbol dispatch to expose the actual matcher
execution, on the same inputs and in the same realm as GetMethod. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open StringScripts (World)
open RegExpItems (driver)
open RegExpSetSite (Literal)
open Strings.Protocol.Pair (input)

def matching (x : Literal) (arg e : Input) (h : World) : Option World := do
  let (.object j,u) ← invoke .matching x arg h | none
  if inspect u j e then some u else none

def Matching (x : Literal) (arg e : Input) (h u : World) :=
  ∃ s c t j, Evaluated h arg s ∧ Found h .matching s ∧ Created h x c t ∧
    (hook .matching c).Read t ∧
    (∀ ed, Strings.Protocol.Executed ed (bridge .matching c x.flags)
      (input .matching s c.id) t (.normal (some (.object j)),u)) ∧
    Objects.RegExpMatches.Executed (RegExpUnicode.library (driver c x.flags)) t
      (.object c.id) (.primitive (.text s)) (.normal (.object j),u) ∧
    RegExpArrayResult.Origin 1 j u ∧ Matched u j e

theorem matched (ok : matching x arg e h = some u) : Matching x arg e h u := by
  obtain ⟨⟨v,w⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object j =>
    dsimp only at rest
    split at rest
    next hit =>
      cases rest
      obtain ⟨s,c,t,value,method,made,hookRead,used,seen⟩ := called done
      obtain ⟨ran,origin⟩ := RegExpUnicode.success
        (d := driver c x.flags) (i := c.id) (arg := .primitive (.text s)) (h := t) used
      exact ⟨s,c,t,j,value,method,made,hookRead,seen,ran,origin,inspected hit⟩
    next => cases rest
  | _ => cases rest

def find (x : Literal) (arg : Input) (n : Nat) (h : World) : Option World := do
  let (.primitive d,u) ← invoke .search x arg h | none
  if Harness.same d (.number (.ofNat n)) then some u else none

def Search (x : Literal) (arg : Input) (n : Nat) (h u : World) :=
  ∃ s c t d, Evaluated h arg s ∧ Found h .search s ∧ Created h x c t ∧
    (hook .search c).Read t ∧
    (∀ ed, Strings.Protocol.Executed ed (bridge .search c x.flags)
      (input .search s c.id) t (.normal (some (.primitive d)),u)) ∧
    Objects.RegExpQuery.Executed (RegExpUnicode.library (driver c x.flags)).exec t
      (.object c.id) (.primitive (.text s)) (.normal (.primitive d),u) ∧
    Harness.same d (.number (.ofNat n)) = true

theorem searched (ok : find x arg n h = some u) : Search x arg n h u := by
  obtain ⟨⟨v,w⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    dsimp only at rest
    split at rest
    next hit =>
      cases rest
      obtain ⟨s,c,t,value,method,made,hookRead,used,seen⟩ := called done
      exact ⟨s,c,t,d,value,method,made,hookRead,seen,Objects.RegExpQuery.run_iff.mp used,hit⟩
    next => cases rest
  | _ => cases rest

end JsProof.Test262.RegExpText
