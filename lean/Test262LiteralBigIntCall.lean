import Test262LiteralBigIntHeap

/-!
A method holds its home object. Property lookup and call use the expression's receiver, including when lookup reaches the class prototype. Class methods are always strict and non-enumerable. Both admitted method bodies return string literals without performing further effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralBigInt
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Closure Registry fresh retrieve Probe)

open Objects (Search search search_iff)
open Objects.ClassDefinition (Defined install install_iff)

def slot (f : ObjectId) (cls : Bool) :=
  if cls then Objects.ClassDefinition.method f else Descriptor.fresh (.object f)

def createMethod (h : Store) (home : ObjectId) (strict cls : Bool) (m : Method) :
    Option (ObjectId × Store) := do
  let s ← label m.n
  let (f,t) := LiteralMethod.reserve h s 0 .ordinary
  let u ← define t home (.string s) (slot f cls)
  pure (f,{u with extra := (f,⟨home,.ordinary,cls || strict,0,m.body⟩)::u.extra})

theorem createdMethod {h home strict cls m f t}
    (ok : createMethod h home strict cls m = some (f,t)) :
    ∃ s, Canonical m.n s ∧
      retrieve f t.extra = some ⟨home,.ordinary,cls || strict,0,m.body⟩ ∧
      (∃ o, t.node home = some o ∧
        o.own (.string s) = some (.data (.object f) true (!cls) true)) ∧
      (∀ other, other ≠ f → retrieve other t.extra = retrieve other h.extra) := by
  obtain ⟨s,converted,ok⟩ := unpack ok
  obtain ⟨u,made,ok⟩ := unpack ok
  cases ok
  obtain ⟨⟨o,node,own⟩,same,_⟩ := (defined.mp made).effect
  refine ⟨s,(label_iff.mp converted).2,LiteralMethod.registered _ _,⟨o,node,?_⟩,?_⟩
  · cases cls <;> exact own
  · intro other ne
    have otherId : h.nodes.length ≠ other := fun e => ne e.symm
    change retrieve other ((h.nodes.length,_)::u.extra) = _
    rw [LiteralMethod.retained _ _ otherId,same]

structure Call where
  id : ObjectId
  receiver : ObjectId
  owner : ObjectId
  returned : Text

def invoke (h : Store) (id : ObjectId) (s : Text) : Option Call := do
  let (owner,.object f) ← read h id (.string s) | none
  let c ← retrieve f h.extra
  guard (owner == c.home)
  pure ⟨f,id,owner,c.body⟩

theorem dispatched {h id s call} (ok : invoke h id s = some call) :
    call.receiver = id ∧
    (∀ hooks, Objects.Get hooks h id (.string s) (.object id) (h.nodes.length+1)
      (.normal (.object call.id),h)) ∧
    ∃ c, retrieve call.id h.extra = some c ∧ call.owner = c.home ∧ call.returned = c.body := by
  obtain ⟨⟨owner,v⟩,seen,ok⟩ := unpack ok
  cases v with
  | object f =>
    obtain ⟨c,found,ok⟩ := unpack ok
    obtain ⟨_,home,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,(ordinary_get seen).2,c,found,Nat.eq_of_beq_eq_true (GeneratorMeta.guarded home),rfl⟩
  | _ => cases ok

def doMethod (strict : Bool) (h : Store) (m : Method) : Option (Call × Store) := do
  let (home,t) := h.allocate fresh
  let (f,u) ← createMethod t home strict false m
  let call ← invoke u home m.via
  guard (f == call.id)
  pure (call,u)

def doClass (h : Store) (m : Method) : Option (Call × Store) := do
  let (ctor,home,t) ← classBase h
  let (f,u) ← createMethod t home true true m
  let (receiver,w) ← construct u ctor
  let call ← invoke w receiver m.via
  guard (f == call.id)
  pure (call,w)

theorem arrived {h home strict cls m f t i k call} {last : Store}
    (made : createMethod h home strict cls m = some (f,t))
    (same : last.extra = t.extra) (ok : invoke last i k = some call) (id : f = call.id) :
    call.owner = home ∧ call.returned = m.body := by
  obtain ⟨_,_,reg,_⟩ := createdMethod made
  obtain ⟨c,get,which,out⟩ := (dispatched ok).2.2
  rw [same,← id,reg] at get
  cases get
  exact ⟨which,out⟩

theorem objectDispatch {strict h m call t} (ok : doMethod strict h m = some (call,t)) :
    call.receiver = call.owner ∧ call.returned = m.body ∧
    invoke t call.receiver m.via = some call := by
  obtain ⟨⟨f,w⟩,made,ok⟩ := unpack ok
  obtain ⟨out,called,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases ok
  have id := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded same)
  have agrees := arrived made rfl called id
  rw [(dispatched called).1]
  exact ⟨agrees.1.symm,agrees.2,called⟩

theorem classDispatch {h m call t} (ok : doClass h m = some (call,t)) :
    ∃ ctor home u f w, classBase h = some (ctor,home,u) ∧
    createMethod u home true true m = some (f,w) ∧
    construct w ctor = some (call.receiver,t) ∧
    w.node call.receiver = none ∧ call.receiver ≠ home ∧
    call.owner = home ∧ call.returned = m.body ∧ invoke t call.receiver m.via = some call := by
  obtain ⟨⟨ctor,home,u⟩,made,ok⟩ := unpack ok
  obtain ⟨⟨f,w⟩,defined,ok⟩ := unpack ok
  obtain ⟨⟨i,v⟩,madeReceiver,ok⟩ := unpack ok
  obtain ⟨out,called,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases ok
  have receiver := (dispatched called).1
  rw [receiver]
  obtain ⟨_,_,absent,_,preserved⟩ := constructed madeReceiver
  have id := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded same)
  have agrees := arrived defined preserved called id
  refine ⟨ctor,home,u,f,w,made,defined,madeReceiver,absent,?_,agrees.1,agrees.2,called⟩
  intro eq
  obtain ⟨_,_,_,⟨_,present,_⟩,_⟩ := createdMethod defined
  rw [eq,present] at absent
  cases absent

end JsProof.Test262.LiteralBigInt
