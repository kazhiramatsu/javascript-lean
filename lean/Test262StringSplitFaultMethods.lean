import Test262StringSplitFaultConstruct

/-! Assign ordinary own data methods in source order. A closed
registry maps fresh function identities to bodies and receivers.
Well-known symbols are read on the corresponding constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringSplitFault
open Objects
open Values (Text Datum Number)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open StringSplit (splitFn splitKey symbolKey)

open RegExpMatch (Lookup Resolved resolve resolved)

inductive Field where
  | primitive | splitter | string | number
  deriving Lean.ToExpr

def Field.key : Field → Key
  | .primitive => StringScripts.primitiveKey
  | .splitter => symbolKey
  | .string => Conversion.toStringKey
  | .number => Conversion.valueOfKey

def Field.refs : Field → List Lookup
  | .primitive => [⟨symbolCtor,PrimitiveHome.key "toPrimitive",
    .symbol Symbols.Constant.toPrimitive.id⟩]
  | .splitter => [⟨symbolCtor,PrimitiveHome.key "split",
    .symbol (StringEdition.symbol .split)⟩]
  | _ => []

inductive Body where
  | custom (msg : Option Text)
  | poison
  | empty
  deriving Lean.ToExpr

abbrev Entries := List (Field × Body)
structure Closure where
  id : ObjectId
  owner : ObjectId
  body : Body
abbrev Methods := List Closure

def fn := GeneratorMeta.fn functionProto "" 0

def fields (i : ObjectId) : Entries → World → Methods → Option (World × Methods)
  | [],h,ms => some (h,ms)
  | (f,b)::xs,h,ms => do
    guard (resolve h f.refs)
    let (j,t) := h.allocate fn
    let u ← RegExpMatchReject.put t i f.key (.object j)
    fields i xs u (⟨j,i,b⟩::ms)

inductive Built (i : ObjectId) : Entries → World → Methods → World → Methods → Prop where
  | nil : Built i [] h ms h ms
  | cons {h : World} {f : Field} : Resolved h f.refs →
      h.allocate fn = (j,t) → h.node j = none → t.node j = some fn →
      Set getter t i f.key (.object j) (.object i) 3 (.normal true,u) →
      Built i xs u (⟨j,i,b⟩::ms) w next → Built i ((f,b)::xs) h ms w next

theorem built (ok : fields i xs h ms = some (w,next)) : Built i xs h ms w next := by
  induction xs generalizing h ms with
  | nil => cases ok; exact .nil
  | cons item xs ih =>
    obtain ⟨f,b⟩ := item
    rw [fields] at ok
    obtain ⟨_,refs,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,write,more⟩ := Assign.bind_some_iff.mp rest
    exact .cons (resolved (GeneratorMeta.guarded refs)) rfl (h.allocate_fresh fn)
      (h.node_allocate _) (RegExpMatchReject.written write) (ih more)

def load (xs : Entries) (h : World) (ms : Methods) : Option (ObjectId × World × Methods) := do
  let (i,t) := h.allocate (proto 0)
  return (i,← fields i xs t ms)

def Loaded (xs : Entries) (h : World) (ms : Methods) (i : ObjectId) (u : World) (gs : Methods) :=
  ∃ t, h.allocate (proto 0) = (i,t) ∧ h.node i = none ∧ t.node i = some (proto 0) ∧
    Built i xs t ms u gs

theorem loaded (ok : load xs h ms = some (i,u,gs)) : Loaded xs h ms i u gs := by
  unfold load at ok
  obtain ⟨⟨_,_⟩,setup,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,rfl,h.allocate_fresh (proto 0),h.node_allocate _,built setup⟩

end JsProof.Test262.StringSplitFault
