import Test262RegExpNamedIteratorClone

/-! IsRegExp and the global flag check precede the symbol lookup.
The receiver is the actual RegExp object. Its sole argument in the hook
call is the primitive String value used by the source expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open StringFlags (matchAll)
open Strings.Protocol (Input getV Executed)

def dispatch (x : Site) (h : World) (fn self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  if fn = .object matchAll ∧ self = x.self then
    let [v] := args | none
    let out ← RegExpMatchAll.run (matchOps x) h self v
    return out.map fun q => .object q.id
  else none

def ops (x : Site) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x}

def input (x : Site) (s : Text) : Input := ⟨.matchAll,text s,x.self,.undef⟩

def ready (x : Site) (h : World) : Option World := do
  let (.normal true,u) ← (ops x).strings.isRegExp h x.self | none
  let (.normal f,t) ← (ops x).strings.conversion.get u x.id Strings.Protocol.flags | none
  guard (decide (f = text [103]))
  return t

def Ready (x : Site) (h t : World) :=
  ∃ u, (ops x).strings.isRegExp h x.self = some (.normal true,u) ∧
    (ops x).strings.conversion.get u x.id Strings.Protocol.flags = some (.normal (text [103]),t)

theorem ready_ok (ok : ready x h = some t) : Ready x h t := by
  obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next u =>
    obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp rest
    split at tail
    next f w =>
      obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      have eq : f = text [103] := of_decide_eq_true (GeneratorMeta.guarded valid)
      subst f;exact ⟨u,test,read⟩
    next => cases tail
  next => cases rest

theorem exposed (checked : Ready x h w)
    (got : getV (ops x) w (input x s) = some (.normal (.object matchAll),z))
    (callable : (ops x).strings.conversion.callable z (.object matchAll) = true)
    (run : RegExpMatchAll.run (matchOps x) z x.self (text s) = some (.normal q,t)) :
    Executed .es2025 (ops x) (input x s) h (.normal (some (.object q.id)),t) := by
  have delivered : (ops x).strings.conversion.call z (.object matchAll) (input x s).pattern
      (input x s).actuals = some (.normal (.object q.id),t) := by
    change dispatch x z (.object matchAll) x.self [text s] = _
    rw [dispatch,ite_eq_left ⟨rfl,rfl⟩,run];rfl
  obtain ⟨_,rx,read⟩ := checked
  change Strings.Protocol.Then ((ops x).strings.isRegExp h x.self)
    (Strings.Protocol.Guarded (ops x) (input x s) x.id) _
  refine .normal rx (.normal read ?_)
  have converted : Strings.toText (ops x).strings w (text [103]) = some (.normal [103],w) := rfl
  refine .normal converted ?_
  exact .normal got (.called rfl callable delivered)

end JsProof.Test262.RegExpNamedIterator
