import ObjectRegExpNext
import Test262RegExpWordStart
import Test262StringFlagsProperty

/-! A fresh dot matcher is cloned before the prototype handler changes.
The fixed identity on the generator closes over the private matcher.
Only subsequent requests perform a dynamic lookup of exec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.RegExpActions
open Objects
open Values (Text)
open PrimitiveHome (key)
open StringScripts (World State proto getter)
open RegExpWord (launch matcherId generatorId)
open RegExpExec (execKey)
open RegExpIterator (matcher globalId)

structure Input where
  subject : Text
  global : Bool
  deriving Lean.ToExpr

def Input.request (x : Input) : RegExpExec.Request := ⟨matcherId,x.subject,x.global,false⟩

def Input.create (x : Input) : StringFlags.Realm :=
  {(matcher x.global).2 with heap := (launch x.global).2}

structure Created (x : Input) : Prop where
  clone : RegExpIterator.Cloned .dot x.subject x.global
    (RegExpIterator.clone .dot x.subject x.global)
  matcher : (RegExpIterator.clone .dot x.subject x.global).id = matcherId
  fresh : (RegExpIterator.matcher x.global).2.heap.node generatorId = none
  generator : x.create.heap.node generatorId = some (proto RegExpIterator.prototype)
  record : StringFlags.original x.create.scope matcherId = some (RegExpIterator.flags x.global)

theorem created {x : Input} (valid : Strings.allowed x.subject = true) : Created x :=
  ⟨RegExpIterator.cloned .dot (Strings.allowed_iff.mp valid) _,rfl,
    (matcher x.global).2.heap.allocate_fresh (proto RegExpIterator.prototype),rfl,rfl⟩

inductive Change (A : Type) where
  | getter
  | callback (b : A)
  deriving Lean.ToExpr

structure Handler (A : Type) where
  realm : StringFlags.Realm
  method : Option (ObjectId × A)

def prototype (h : World) : Option World := do
  let (.object i,t) ← StringMutation.read h globalId (key "RegExp") | none
  let (.object 23,w) ← StringMutation.read t i (key "prototype") | none
  return w

def Prototype (h u : World) :=
  ∃ i t, Get getter h globalId (key "RegExp") (.object globalId) 3 (.normal (.object i),t) ∧
    Get getter t i (key "prototype") (.object i) 3 (.normal (.object StringFlags.prototype),u)

theorem prototype_read (ok : prototype h = some u) : Prototype h u := by
  obtain ⟨⟨v,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive | symbol => cases rest
  | object i =>
    obtain ⟨⟨p,w⟩,read,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next _ eq =>
      cases eq;cases last
      exact ⟨i,t,StringMutation.read_iff.mp first,StringMutation.read_iff.mp read⟩
    next => cases last

variable {A : Type}

def replace (r : StringFlags.Realm) : Change A → Option (Handler A)
  | .getter => do
    let s ← StringFlags.define r StringFlags.prototype execKey (.getter .error)
    return ⟨s,none⟩
  | .callback body => do
    let (i,h) := r.heap.allocate (proto RegExpIterator.functionPrototype)
    let (.normal true,t) ← Objects.set getter h StringFlags.prototype execKey
      (.object i) (.object StringFlags.prototype) 3 | none
    return ⟨{r with heap := t},some (i,body)⟩

inductive Replaced (r : StringFlags.Realm) : Change A → Handler A → Prop where
  | accessor : StringFlags.Defined r StringFlags.prototype execKey (.getter .error) t →
      Replaced r .getter ⟨t,none⟩
  | assign : r.heap.allocate (proto RegExpIterator.functionPrototype) = (i,h) →
      r.heap.node i = none → Objects.Set getter h StringFlags.prototype execKey
        (.object i) (.object StringFlags.prototype) 3 (.normal true,t) →
      Replaced r (.callback b) ⟨{r with heap := t},some (i,b)⟩

theorem replaced {c : Change A} (ok : replace r c = some installed) :
    Replaced r c installed := by
  cases c with
  | getter =>
    obtain ⟨t,ran,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .accessor (StringFlags.defined ran)
  | callback b =>
    obtain ⟨⟨tag,t⟩,write,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next _ eq =>
      cases eq;cases rest
      exact .assign rfl (r.heap.allocate_fresh (proto RegExpIterator.functionPrototype))
        (set_iff.mpr write)
    next => cases rest

def install (r : StringFlags.Realm) (c : Change A) := do
  let t ← prototype r.heap
  replace {r with heap := t} c

def Installed (r : StringFlags.Realm) (c : Change A) (handler : Handler A) :=
  ∃ t, Prototype r.heap t ∧ Replaced {r with heap := t} c handler

theorem installed {c : Change A} (ok : install r c = some handler) :
    Installed r c handler := by
  obtain ⟨t,read,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,prototype_read read,replaced rest⟩

end JsProof.Test262.RegExpActions
