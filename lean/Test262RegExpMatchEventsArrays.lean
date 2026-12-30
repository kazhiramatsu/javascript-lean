import Test262RegExpMatchEventsProxy

/-! Evaluate each P([s]) in order, recording exactly the allocated
target identities. Insert each actual proxy or null into the result
table before evaluating the next element. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 31000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpMatchEvents
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpSearchTrace (record Recorded recorded invoke invoked)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open RegExpExec (lastKey execKey)
open StringSplit (slots Dense dense)
open RegExpSearchTrace (handler result)

def wrap (h : World) (i : ObjectId) := {h with nodes := h.nodes ++ [handler i,fn,proto 0]}

def item (p : Header) (h : World) : Option Text → Option (Option ObjectId × World)
  | none => some (none,h)
  | some s => do
    guard ((here p.names.factory factoryId).check h)
    let a ← Arrays.literal (some 1) (slots [s])
    let (i,t) := h.allocate a
    guard (proxyCtor.check t)
    return (some i,wrap t i)

inductive Item (p : Header) (h : World) :
    Option Text → Option ObjectId → World → Prop where
  | miss : Item p h none none h
  | call : (here p.names.factory factoryId).Read h → Dense a [s] →
      h.node i = none → h.allocate a = (i,t) → t.node i = some a → proxyCtor.Read t →
      Item p h (some s) (some i) (wrap t i)

theorem made (ok : item p h x = some (i,t)) : Item p h x i t := by
  cases x with
  | none => cases ok;exact .miss
  | some s =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    cases f
    exact .call (Lookup.read (GeneratorMeta.guarded a)) (dense c)
      (h.allocate_fresh o) rfl (h.node_allocate o) (Lookup.read (GeneratorMeta.guarded e))

def fill (p : Header) (table : ObjectId) :
    Nat → World → List (Option Text) → Option (List ObjectId × World)
  | _,h,[] => some ([],h)
  | n,h,x::xs => do
    let (i,t) ← item p h x
    let u ← Arrays.insertAtEnd t table n (result i)
    let (more,v) ← fill p table (n+1) u xs
    return (i.toList ++ more,v)

inductive Filled (p : Header) (table : ObjectId) :
    Nat → World → List (Option Text) → List ObjectId → World → Prop where
  | done : Filled p table n h [] [] h
  | next : Item p h x i t → Arrays.Inserted t table n (result i) u →
      Filled p table (n+1) u xs more v → Filled p table n h (x::xs) (i.toList ++ more) v

theorem filled (ok : fill p table n h xs = some (bases,t)) :
    Filled p table n h xs bases t := by
  induction xs generalizing h bases n with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨⟨_,_⟩,a,b⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    obtain ⟨⟨_,_⟩,e,f⟩ := Assign.bind_some_iff.mp d
    cases f
    exact .next (made a) (Arrays.inserted c) (ih e)

end JsProof.Test262.RegExpMatchEvents
