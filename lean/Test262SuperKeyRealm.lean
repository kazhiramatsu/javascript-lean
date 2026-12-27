import Test262SuperKeyRead

/-!
Projection of two ordinary prototypes and the concise methods. Accessor
callbacks distinguish both setter identities. A successful key hook must
pass the original receiver to toString, then set the home prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperKey
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open CompoundAccess (constant)
open Objects.Compound.Property (Expression Hooks)
open SuperRef (Change Parent)
open JsProof.Test262.Runtime (Lexeme)

structure Base where
  id : ObjectId
  setter : Option ObjectId
  value : V

def ordinary : Object := { prototype := some ObjectBox.Brand.ordinary.prototype }

def allocate (setter : Bool) (v : V) (h : World) : Base × World :=
  if setter then
    let (fn,t) := h.allocate (ObjectBox.functionObject 1)
    let (id,w) := t.allocate (ordinary.put (key "p") (.accessor none (some fn) true true))
    (⟨id,some fn,v⟩,w)
  else
    let (id,w) := h.allocate (ordinary.put (key "p") (.fresh v))
    (⟨id,none,v⟩,w)

structure Site where
  first : Base
  second : Base
  home : ObjectId
  method : ObjectId
  index : ObjectId
  convert : ObjectId
  heap : World

def Program.make (p : Program) : Site :=
  let (first,h) := allocate p.action.setter p.first ObjectBox.initial
  let (second,h) := allocate p.action.setter p.second h
  let (method,h) := h.allocate (ObjectBox.functionObject 0)
  let obj : Object := {prototype := some first.id}
  let (home,h) := h.allocate (obj.put (key "m") (.fresh (.object method)))
  let (fn,h) := h.allocate (ObjectBox.functionObject 0)
  let (index,h) := h.allocate (ordinary.put (key "toString") (.fresh (.object fn)))
  ⟨first,second,home,method,index,fn,h⟩

def Site.change (s : Site) : Change :=
  ⟨s.home,s.first.id,s.second.id,.object s.index,key "p"⟩

def Site.enter (s : Site) : Bool :=
  decide (ObjectBox.read s.heap s.home (key "m") = some (.object s.method)) &&
    decide (s.heap.node s.method = some (ObjectBox.functionObject 0))

def Site.invoke (s : Site) (h : World) (fn receiver : V) (args : List V) :
    Option (Outcome State V) := do
  guard (decide (args = []) && decide (fn = .object s.convert) &&
    decide (receiver = .object s.index))
  let (.normal _,t) ← Prototypes.objectSet Proxies.inert h (.object s.home)
    (.object s.second.id) | none
  return (.normal (str "p"),t)

def Site.operations (s : Site) : Conversion.Operations State where
  get h i k := do return (.normal (← ObjectBox.read h i k),h)
  callable h fn := decide (fn = .object s.convert) &&
    decide (h.node s.convert = some (ObjectBox.functionObject 0))
  call := s.invoke

def Site.setter (s : Site) : Calls State := fun fn receiver args h =>
  if decide (receiver = .object s.home) && decide (args.length = 1) then
    if decide (s.first.setter = some fn) then
      (.normal .undef,put h "result" s.first.value)
    else if decide (s.second.setter = some fn) then
      (.normal .undef,put h "result" s.second.value)
    else (.throwValue .undef,h)
  else (.throwValue .undef,h)

def Site.ops (s : Site) : Hooks State :=
  { CompoundAccess.hooks s.operations with calls := s.setter }

def Site.converted (s : Site) : Option World := do
  let exotic ← ObjectBox.read s.heap s.index (.symbol 11)
  guard (decide (exotic = .undef))
  let method ← ObjectBox.read s.heap s.index Conversion.toStringKey
  guard (decide (method = .object s.convert))
  guard (s.operations.callable s.heap method)
  let (.normal result,t) ← s.invoke s.heap method (.object s.index) [] | none
  guard (decide (result = str "p"))
  return t

def hasParent (h : World) (obj parent : ObjectId) : Option Unit := do
  let o ← h.node obj
  guard (decide (o.prototype = some parent))

def Site.capture (s : Site) : Option World := do
  guard s.enter
  guard (decide (s.first.id ≠ s.second.id))
  hasParent s.heap s.home s.first.id
  let t ← s.converted
  hasParent t s.home s.second.id
  return t

structure Site.Route (s : Site) (t : World) : Prop where
  absent : ObjectBox.read s.heap s.index (.symbol 11) = some .undef
  method : ObjectBox.read s.heap s.index Conversion.toStringKey = some (.object s.convert)
  callable : s.operations.callable s.heap (.object s.convert) = true
  called : s.invoke s.heap (.object s.convert) (.object s.index) [] = some (.normal (str "p"),t)

def Site.Moved (s : Site) (t : World) :=
  s.enter = true ∧ s.Route t ∧ s.change.Captured s.ops s.heap t ∧
    Conversion.Exotic.Converts s.operations 11 s.heap (some .string) (.object s.index)
      (.normal (str "p"),t)

variable {s : Site} {h t : World} {i j : ObjectId}

theorem invoked {fn self : V} {args : List V} {v : V}
    (ok : s.invoke h fn self args = some (.normal v,t)) :
    args = [] ∧ fn = .object s.convert ∧ self = .object s.index ∧
      ∃ out, Prototypes.objectSet Proxies.inert h (.object s.home) (.object s.second.id) =
        some (.normal out,t) ∧ v = str "p" := by
  unfold Site.invoke at ok
  obtain ⟨_,call,ok⟩ := unpack ok
  obtain ⟨⟨tag,_⟩,set,done⟩ := unpack ok
  cases tag <;> cases done
  have fact := guarded call
  rw [Bool.and_eq_true,Bool.and_eq_true] at fact
  exact ⟨of_decide_eq_true fact.1.1,of_decide_eq_true fact.1.2,of_decide_eq_true fact.2,_,set,rfl⟩

theorem parent_iff : hasParent h i j = some () ↔ Parent h i j := by
  constructor
  · intro ok
    obtain ⟨o,node,guard⟩ := unpack ok
    exact ⟨o,node,of_decide_eq_true (guarded guard)⟩
  · rintro ⟨o,node,proto⟩
    rw [hasParent,node]
    dsimp only [Bind.bind,Option.bind]
    rw [decide_eq_true proto];rfl

theorem converted_iff : s.converted = some t ↔ s.Route t := by
  unfold Site.converted
  constructor
  · intro ok
    obtain ⟨ego,missing,ok⟩ := unpack ok
    obtain ⟨_,absent,ok⟩ := unpack ok
    obtain ⟨method,get,ok⟩ := unpack ok
    obtain ⟨_,target,ok⟩ := unpack ok
    obtain ⟨_,callable,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,ran,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,result,done⟩ := unpack ok
    cases done
    have a := of_decide_eq_true (guarded absent)
    have b := of_decide_eq_true (guarded target)
    have c := of_decide_eq_true (guarded result)
    cases a;cases b;cases c
    exact ⟨missing,get,guarded callable,ran⟩
  · intro ok
    rw [ok.absent]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.method]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.callable,ok.called,decide_eq_true (Eq.refl (Objects.Value.object s.convert))];rfl

theorem Site.Route.converts (r : s.Route t) :
    Conversion.Exotic.Converts s.operations 11 s.heap (some .string) (.object s.index)
      (.normal (str "p"),t) := by
  have first : s.operations.get s.heap s.index (.symbol 11) = some (.normal .undef,s.heap) := by
    dsimp only [operations]
    rw [r.absent];rfl
  have second : s.operations.get s.heap s.index Conversion.toStringKey =
      some (.normal (.object s.convert),s.heap) := by
    dsimp only [operations]
    rw [r.method];rfl
  exact Conversion.Exotic.FromObject.fallback first rfl
    (.immediate (.called (out := (.normal (str "p"),t)) second r.callable r.called))

theorem moved_iff : s.capture = some t ↔ s.Moved t := by
  constructor
  · intro ok
    unfold Site.capture at ok
    obtain ⟨_,entry,ok⟩ := unpack ok
    obtain ⟨_,different,ok⟩ := unpack ok
    obtain ⟨⟨⟩,before,ok⟩ := unpack ok
    obtain ⟨_,converted,ok⟩ := unpack ok
    obtain ⟨⟨⟩,after,done⟩ := unpack ok
    cases done
    have route := converted_iff.mp converted
    have changed := route.converts
    refine ⟨guarded entry,route,⟨parent_iff.mp before,?_,parent_iff.mp after,
      of_decide_eq_true (guarded different)⟩,changed⟩
    change CompoundAccess.toKey s.operations s.heap (.object s.index) = _
    rw [CompoundAccess.toKey,Conversion.Exotic.run_iff.mpr changed];rfl
  · rintro ⟨entry,route,cap,_⟩
    have distinct : s.first.id ≠ s.second.id := cap.different
    have first : Parent s.heap s.home s.first.id := cap.before
    have last : Parent t s.home s.second.id := cap.after
    rw [Site.capture,entry,decide_eq_true distinct]
    dsimp only [guard,ite_true,Bind.bind,Option.bind]
    rw [parent_iff.mpr first]
    dsimp only
    rw [converted_iff.mpr route]
    dsimp only
    rw [parent_iff.mpr last];rfl
end JsProof.Test262.SuperKey
