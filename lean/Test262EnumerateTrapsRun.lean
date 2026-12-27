import Test262EnumerateTrapsHandler

/-!
The outer proxy acquires all traps via the inner proxy. Object.getOwnPropertyNames
returns a fresh array. Descriptor conversion has no user-visible calls in
this fragment. Each get enforces the outer proxy as receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateTraps
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input)
open Values (Text)
def stringKeys (o : Object) : List Key :=
  o.ownKeys.filter fun k => match k with | .string _ => true | _ => false

def returnNames (h : HeapState) (o : Object) : Outcome Effects (List Key) :=
  let keys := stringKeys o
  match Objects.Enumerate.create arrayFactory h (keys.map Objects.Enumerate.nameValue) with
  | some (_,t) => (.normal keys,record t (.listed keys))
  | none => denied h

def route (fn expected self target : ObjectId) : Bool :=
  fn == expected && self == inner && target == base

def listTrap (h : HeapState) (fn self target : ObjectId) : Outcome Effects (List Key) :=
  if route fn keysFn self target then
    match h.node target with
    | some o => returnNames h o
    | none => denied h
  else denied h

def descriptorTrap (h : HeapState) (fn self target : ObjectId) (k : Key) :
    Outcome Effects Proxies.Report :=
  if route fn ownFn self target then
    match h.node target with
    | none => denied h
    | some o =>
      let d := o.own k
      (.normal ((d.map Proxies.Report.full).getD .missing),record h (.descriptor k d))
  else denied h

def readTrap (h : HeapState) (fn self target : ObjectId) (k : Key) (receiver : V) :
    Outcome Effects V :=
  if route fn readFn self target && decide (receiver = .object outer) then
    match (h.node target).bind (fun o => o.own k) with
    | some (.data v ..) => (.normal v,record h (.get k v))
    | _ => denied h
  else denied h

def hooks (active : Bool) : Proxies.Hooks Effects :=
  {Proxies.inert with
    link := fun _ id => if id = outer then .live base inner else .ordinary
    lookup := select active
    keys := listTrap
    own := descriptorTrap
    read := readTrap}

def ops (active : Bool) :=
  Objects.Enumerate.proxied arrayFactory (hooks active) noCall

abbrev Report := Objects.Enumerate.Trace Effects

def Event.methodName : Event → Option Text
  | .lookup (.string k) _ => some k
  | _ => none

def Event.render (m : Messages) : Event → Option Text
  | .listed _ => some m.ownKeys
  | .descriptor (.string k) _ => some (m.descriptor ++ k)
  | .get (.string k) _ => some (m.read ++ k)
  | .lookup _ _ => some []
  | _ => none

def printed (m : Messages) (es : Effects) : Option Text := do
  return m.initial ++ (← es.mapM (Event.render m)).flatten

def correctLog (es : Effects) : Program → Bool
  | .logging _ words _ expected => decide (printed words es = some expected)
  | .missing expected => decide (es.mapM Event.methodName = some expected)

def Program.run (p : Program) : Option Report := do
  let h ← beginRun p
  Objects.Enumerate.run (ops p.active) h p.method (.object outer)

def Program.check (p : Program) (helper : Bool) : Bool :=
  p.active == helper && match p.run with
    | some ⟨.normal _,h,_⟩ => correctLog h.extra.reverse p
    | _ => false
end JsProof.Test262.EnumerateTraps
