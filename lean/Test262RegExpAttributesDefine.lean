import Test262RegExpNamed

/-! Ordinary Object.defineProperty with a fresh partial descriptor.
A getter can be created inline or installed from an earlier binding.
The current heap stores the method identity used by the flags and
exec reads. A public flag override leaves the matcher slots untouched. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAttributes
open Objects
open Values (Datum)
open PrimitiveHome (key)
open StringScripts (State World proto)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpClosures (Frame Body Base top)

def objectId := RegExpProtocol.initial.nodes.length
def defineId := objectId + 1

def initial : Frame :=
  let h := RegExpProtocol.initial
  let root := ((h.node globalId).getD {}).put (key "Object") (BoxedBrand.link objectId)
  let ctor := proto functionPrototype [(key "defineProperty",BoxedBrand.link defineId)]
  {heap := (((h.setNode globalId root).allocate ctor).2.allocate (proto functionPrototype)).2}

def method : List Lookup :=
  [⟨globalId,key "Object",.object objectId⟩,⟨objectId,key "defineProperty",.object defineId⟩]

theorem installed : Resolved initial.heap method := resolved rfl

inductive Attribute where
  | data (d : Datum)
  | getter (body : Body)
  | named (ref : String)
  deriving Lean.ToExpr

def field (x : Frame) : Attribute → Option (Key × Objects.Value × Frame)
  | .data d => some (key "value",.primitive d,x)
  | .getter body =>
    let (fn,y) := x.allocate body
    some (key "get",.object fn,y)
  | .named name => do
    let i ← Base.id top x.heap (.named name)
    let _ ← x.method i
    return (key "get",.object i,x)

inductive Field (x : Frame) : Attribute → Key → Objects.Value → Frame → Prop where
  | data : Field x (.data d) (key "value") (.primitive d) x
  | getter : x.allocate b = (fn,y) → y.method fn = some b → Field x (.getter b)
      (key "get") (.object fn) y
  | named : Base.id top x.heap (.named name) = some i → x.method i = some b →
      Field x (.named name) (key "get") (.object i) x

theorem provided (ok : field x attr = some (k,v,t)) : Field x attr k v t := by
  cases attr with
  | data => cases ok;exact .data
  | getter b =>
    cases ok
    exact .getter rfl (RegExpClosures.allocated x b).2.2
  | named name =>
    rw [field] at ok
    obtain ⟨i,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨b,fn,done⟩ := Assign.bind_some_iff.mp rest
    cases done;exact .named found fn

def descriptor (x : Frame) (attr : Attribute) : Option (ObjectId × Frame) := do
  let (j,u) := x.heap.allocate (proto 0)
  let (k,v,y) ← field {x with heap := u} attr
  return (j,{y with heap := y.heap.setNode j (proto 0 [(k,.fresh v)])})

def Described (x : Frame) (attr : Attribute) (j : ObjectId) (t : Frame) :=
  ∃ u k v y, x.heap.allocate (proto 0) = (j,u) ∧ x.heap.node j = none ∧
    Field {x with heap := u} attr k v y ∧ t = {y with heap := y.heap.setNode j (proto 0 [(k,.fresh v)])}

theorem described (ok : descriptor x attr = some (j,t)) : Described x attr j t := by
  rw [descriptor] at ok
  dsimp only at ok
  obtain ⟨⟨k,v,y⟩,made,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨_,k,v,y,rfl,x.heap.allocate_fresh _,provided made,rfl⟩

def hooks (x : Frame) : Properties.Hooks State :=
  ⟨RegExpNamed.getter x,fun _ i => (x.method i).isSome⟩

def define (x : Frame) (ref : String) (k : Key) (attr : Attribute) : Option Frame := do
  if resolve x.heap method then
    let i ← Base.id top x.heap (.named ref)
    let (j,y) ← descriptor x attr
    let (.normal (.object r),t) ← Properties.defineProperty .object (hooks y)
      y.heap 3 (.object i) k (.object j) | none
    if i = r then return {y with heap := t} else none
  else none

def Defined (x : Frame) (ref : String) (k : Key) (attr : Attribute) (u : Frame) :=
  Resolved x.heap method ∧ ∃ i j y, Base.id top x.heap (.named ref) = some i ∧
    Described x attr j y ∧ Properties.defineProperty .object (hooks y) y.heap 3 (.object i)
      k (.object j) = some (.normal (.object i),u.heap) ∧ u = {y with heap := u.heap} ∧
    u.literals = x.literals

theorem defined (ok : define x name k attr = some u) : Defined x name k attr u := by
  unfold define at ok
  split at ok
  next path =>
    obtain ⟨i,id,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,y⟩,created,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨code,t⟩,run,done⟩ := Assign.bind_some_iff.mp rest
    cases code with
    | throwValue | typeError => cases done
    | normal v =>
      cases v with
      | primitive | symbol => cases done
      | object r =>
        dsimp only at done
        split at done
        next eq =>
          subst r;cases done
          have made := described created
          refine ⟨resolved path,i,j,y,id,made,run,rfl,?_⟩
          obtain ⟨_,_,_,_,_,_,init,rfl⟩ := made
          cases init with
          | data | named => rfl
          | getter allocated => cases allocated;rfl
        next => cases done
  next => cases ok

end JsProof.Test262.RegExpAttributes
