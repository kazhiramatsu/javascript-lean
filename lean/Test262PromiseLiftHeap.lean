import Test262PromiseLiftSyntax

/-!
An explicit heap projects the reachable own and inherited properties. A primitive uses an ephemeral wrapper for lookup. A proxy with an empty handler delegates to its target with the original proxy receiver. The two accessors return their receiver or throw a fresh sentinel, retaining the call log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (Object ObjectId Descriptor Key Completion)

def voidHook : ObjectId := 25
def emptyObject : ObjectId := 26
def thenableCtor : ObjectId := 27

def Target.value : Target → Val
  | .primitive v => v
  | .prototype => .object proto
  | _ => .object target

def Target.location : Target → ObjectId
  | .proxy => wrapped
  | .prototype => proto
  | _ => target

def Target.branded : Target → Bool
  | .pending | .fulfilled _ => true
  | _ => false

def Target.ledger : Target → Ledger
  | .pending => ({} : Ledger).alloc
  | .fulfilled v => ({} : Ledger).alloc.notify 0 [] (.fulfilled (.scalar v))
  | .proxy => ({} : Ledger).alloc.notify 0 [] (.fulfilled (.scalar .undef))
  | _ => {}

def Target.parent : Target → ObjectId
  | .pending | .fulfilled _ => proto
  | .primitive _ | .inherited => wrapperProto
  | _ => objectProto

def Member.descriptor : Member → Option Descriptor
  | .inherited => none
  | .accessor => some (.accessor (some poison) none false false)
  | .data v => some (.fresh v)
  | .capture => some (.fresh (.object watch))
  | .counter => some (.fresh (.object voidHook))
  | .throws => some (.fresh (.object thrower))

def withMember (o : Object) (slot : Member) : Object :=
  match slot.descriptor with
  | some d => o.put thenKey d
  | none => o

def withCtor (o : Object) : Ctor → Object
  | .inherited | .replace => o
  | .deleted => o.erase ctorKey
  | .data v => o.put ctorKey (.fresh v)
  | .accessor => o.put ctorKey (.accessor (some poison) none false false)
  | .custom => o.put ctorKey (.fresh (.object carrier))

def speciesDesc := Descriptor.accessor (some getter) none false true
def methodDesc (fn : ObjectId) := Descriptor.data (.object fn) true false true

def Trial.baseNode (p : Trial) : Object :=
  let o := withCtor {prototype := some p.base.parent} p.ctor
  if p.base.parent == wrapperProto || p.base == .proxy then o else withMember o p.member

def Trial.prototypeNode (p : Trial) : Object :=
  let fn := if p.base == .proxy then voidHook else builtin
  {prototype := some objectProto, properties := [(ctorKey,methodDesc native),(thenKey,methodDesc fn)]}

def Trial.ownerNode (p : Trial) : Object :=
  let d := if p.ctor == .replace then Descriptor.data (.object fails) false false true else speciesDesc
  {prototype := some objectProto,properties := [(speciesKey,d)]}

def Trial.wrapperNode (p : Trial) : Object :=
  let o : Object := {prototype := some objectProto}
  let parent := if p.base == .inherited then o.put ctorKey (methodDesc thenableCtor) else o
  if p.base.parent == wrapperProto then withMember parent p.member else o

def Trial.initial (p : Trial) : Heap :=
  let wrap : Object := {prototype := some proto}
  let holder : Object := {prototype := some objectProto,properties := [(speciesKey,.fresh (.object subclass))]}
  let obj : Object := {properties := [(ctorKey,methodDesc ordinary)]}
  ⟨[p.baseNode,wrap,p.prototypeNode,p.ownerNode,holder,{prototype := some native},
    {},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{prototype := some proto},{},obj,p.wrapperNode,{},{},{}],
    {ledger := p.base.ledger}⟩

def log (h : Heap) (e : Event) : Heap :=
  {h with extra := {h.extra with trace := h.extra.trace ++ [e]}}

def calls : Objects.Calls Effects := fun fn receiver _ h =>
  let after := log h (.access fn receiver)
  if fn == getter then (.normal receiver,after)
  else if fn == poison then (.throwValue (.object errorId),after)
  else (.typeError,after)

def read (h : Heap) (id : ObjectId) (key : Key) (v : Val) : ResultOf Val :=
  Objects.get calls (log h (.read key v)) id key v 4

def resume (o : ResultOf Val) (k : Val → Heap → ResultOf Val) : ResultOf Val :=
  o.bind (fun pair => Objects.Outcome.bind pair k)

theorem getter_this (v : Val) (h : Heap) :
    calls getter v [] h = (.normal v,log h (.access getter v)) := rfl

theorem poisoned (v : Val) (h : Heap) :
    calls poison v [] h = (.throwValue (.object errorId),log h (.access poison v)) := rfl

theorem abrupt (h : Heap) (v : Val) (k : Val → Heap → ResultOf Val) :
    resume (some (.throwValue v,h)) k = some (.throwValue v,h) ∧
    resume (some (.typeError,h)) k = some (.typeError,h) := ⟨rfl,rfl⟩

theorem observe_access {h : Heap} {id fn : ObjectId} {key : Key}
    {entry : Objects.Found} {receiver : Val}
    (found : Objects.search (log h (.read key receiver)) id key 4 = some (some entry))
    {setter : Option ObjectId} {en conf : Bool}
    (field : entry.descriptor = .accessor (some fn) setter en conf) :
    read h id key receiver = some (calls fn receiver [] (log h (.read key receiver))) := by
  unfold read Objects.get
  rw [found]
  change some (Objects.readDescriptor calls _ _ (some entry.descriptor)) = _
  rw [field]
  rfl

end JsProof.Test262.PromiseLift
