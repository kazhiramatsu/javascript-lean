import Test262RegExpTextCollectPipe

/-! String.prototype.matchAll gets the global flags before resolving
the hook. Keep the actual receiver primitive and the original identity
of the regular expression throughout this preflight. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect.Direct
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpBorrowedText (Call Literal)
open RegExpTextClone (compile)
open Strings.Protocol (Input getV)
open StringFlags (matchAll)

def text (s : Text) := Objects.Value.primitive (.text s)
def input (x : Call) (s : Text) : Input := ⟨.matchAll,text s,x.self,.undef⟩

def literal (r : Literal) (h : World) : Option (Call × World) := do
  let c ← compile r
  let (ctx,t) := RegExpCursor.create ⟨c.code,r.flags⟩ h
  return (⟨ctx,r,c.full⟩,t)

def Created (r : Literal) (h : World) (x : Call) (t : World) :=
  x.literal = r ∧ compile r = some ⟨x.context.code,x.full⟩ ∧
  RegExpCursor.create ⟨x.context.code,r.flags⟩ h = (x.context,t) ∧
  h.node x.context.id = none ∧ t.node x.context.id = some StringFlags.literal

theorem created (ok : literal r h = some (x,t)) : Created r h x t := by
  obtain ⟨c,code,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  obtain ⟨miss,here,_⟩ := RegExpCursor.allocated ⟨c.code,r.flags⟩ h
  exact ⟨rfl,code,rfl,miss,here⟩

def dispatch (x : Call) (h : World) (fn self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  if fn = .object matchAll ∧ self = x.self then
    let [arg] := args | none
    let out ← RegExpMatchAll.run (RegExpTextClone.ops x) h self arg
    return out.map fun q => .object q.id
  else none

def ops (x : Call) : Strings.Protocol.Ops State :=
  let source := StringFlags.ops (RegExpMatches.scope (some x.inst))
  {source with strings.conversion.call := dispatch x}

def checkFlags (x : Call) (h : World) : Option World := do
  let o := ops x
  let (.normal true,u) ← o.strings.isRegExp h x.self | none
  let (.normal v,t) ← o.strings.conversion.get u x.context.id Strings.Protocol.flags | none
  guard (!Strings.nullish v)
  let (.normal s,w) ← Strings.toText o.strings t v | none
  guard (s.contains 103)
  return w

def Guarded (x : Call) (h w : World) :=
  let o := ops x
  ∃ u v t s, o.strings.isRegExp h x.self = some (.normal true,u) ∧
    o.strings.conversion.get u x.context.id Strings.Protocol.flags = some (.normal v,t) ∧
    Strings.nullish v = false ∧ Strings.toText o.strings t v = some (.normal s,w) ∧
    s.contains 103 = true

theorem guarded (ok : checkFlags x h = some w) : Guarded x h w := by
  obtain ⟨first,rx,next⟩ := Assign.bind_some_iff.mp ok
  split at next
  next u =>
    obtain ⟨val,read,next⟩ := Assign.bind_some_iff.mp next
    split at next
    next v t =>
      obtain ⟨_,yes,next⟩ := Assign.bind_some_iff.mp next
      obtain ⟨converted,got,last⟩ := Assign.bind_some_iff.mp next
      split at last
      next s y =>
        obtain ⟨_,flags,done⟩ := Assign.bind_some_iff.mp last
        cases done
        unfold guard at yes flags
        split at yes
        next notNull =>
          split at flags
          next global =>
            rw [Bool.not_eq_true'] at notNull
            exact ⟨u,v,t,s,rx,read,notNull,got,global⟩
          next => cases flags
        next => cases yes
      next => cases last
    next => cases next
  next => cases next

end JsProof.Test262.RegExpTextCollect.Direct
