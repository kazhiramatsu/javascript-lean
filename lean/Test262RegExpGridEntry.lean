import Test262RegExpGridTable

/-! Each indexing operation resolves the table and counter anew.
The inner receiver is read from the indexed property of the outer
array, and the observed string is assigned to the Script binding.
The stored old value must be the one overwritten by PutValue. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGrid
open Objects
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpFactory (number)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpTemplate (text)
open Values (Text Number)
open Assign (indexKey)

def varRef (name : String) (v : Objects.Value) : Lookup := ⟨globalId,key name,v⟩

def indices (n : Names) (a i : Nat) :=
  [varRef n.table (.object a),varRef n.counter (number i)]

def oldValue (prior : Option Text) := (prior.map text).getD .undef

def extract (n : Names) (a i j : Nat) (target : String) (old : Option Text)
    (want : Text) (h : World) : Option World := do
  if resolve h (indices n a i) then
    let (.object b,u) ← StringMutation.read h a (indexKey i) | none
    if RegExpMatch.Lookup.check ⟨b,indexKey j,text want⟩ u then
      GlobalVar.write globalId u (key target) (oldValue old) (text want)
    else none
  else none

def Extracted (n : Names) (a i j : Nat) (target : String) (old : Option Text)
    (want : Text) (h t : World) :=
  Resolved h (indices n a i) ∧
  ∃ b u, Get getter h a (indexKey i) (.object a) 3 (.normal (.object b),u) ∧
    Get getter u b (indexKey j) (.object b) 3 (.normal (text want),u) ∧
    (∀ strict, GlobalVar.Assigned globalId getter strict u (key target) (oldValue old) (text want) t)

theorem extracted (ok : extract n a i j target old want h = some t) :
    Extracted n a i j target old want h t := by
  unfold extract at ok
  split at ok
  next refs =>
    obtain ⟨⟨base,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases base with
    | primitive | symbol => cases rest
    | object b =>
      dsimp only at rest
      split at rest
      next hit =>
        exact ⟨resolved refs,b,u,StringMutation.read_iff.mp read,
          Lookup.read hit,GlobalVar.assigned getter rest⟩
      next => cases rest
  next => cases ok

def guardPath (p : Program) (a i : Nat) : List Lookup :=
  [varRef p.names.counter (number i),varRef p.names.table (.object a),
    ⟨a,Assign.lengthKey,number p.pairs.length⟩]

def next (n : Names) (i : Nat) (h : World) : Option World :=
  if (varRef n.counter (number i)).check h then
    GlobalVar.write globalId h (key n.counter) (number i) (number (i+1))
  else none

def Advanced (n : Names) (i : Nat) (h t : World) :=
  (varRef n.counter (number i)).Read h ∧ RegExpFactory.Incremented i ∧
  (∀ strict, GlobalVar.Assigned globalId getter strict h (key n.counter)
    (number i) (number (i+1)) t)

theorem advanced (small : i+1 ≤ 2^53) (ok : next n i h = some t) : Advanced n i h t := by
  unfold next at ok
  split at ok
  next read => exact ⟨Lookup.read read,RegExpFactory.incremented small,GlobalVar.assigned getter ok⟩
  next => cases ok

end JsProof.Test262.RegExpGrid
