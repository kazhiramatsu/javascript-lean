import Test262ForwardArgumentsDynamic

/-! The outer frame projects arguments to its initial length and
indexed own data. Neither callee, @@iterator nor parameter links can be
observed here. Arrays have a distinct standard constructor link.
When a factory explicitly returns a local object its declaration may
shadow the Script variable receiving the constructor result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments
open Objects
open Values (Datum)
open DescriptorScripts (Store V normalObject root bindName)
open ForwardReceiver (global callee)

def arrayCtor : ObjectId := 3
def arrayProto : ObjectId := 4
def ctorKey := Key.string (Assignments.ascii "constructor")

def realm : Store :=
  ⟨[{},normalObject,normalObject,normalObject,
    normalObject.put ctorKey (.data (.object arrayCtor) true false true)],{}⟩

def objectBinding : Option String → Store
  | none => realm
  | some x =>
    let (i,h) := realm.allocate normalObject
    bindName h x (.object i)

def actuals (xs : List Datum) := xs.map Objects.Value.primitive

def arguments (h : Store) (xs : List Datum) :=
  h.allocate (Arguments.visible root (actuals xs))

structure Frame where
  heap : Store
  self : V
  args : Option ObjectId
  localVar : Option (String × ObjectId)
  output : Option (String × ObjectId)

def enter (strict : Bool) (h : Store) : Outer → Frame
  | .direct => ⟨h,.object global,none,none,none⟩
  | .iife xs =>
    let (i,t) := arguments h xs
    ⟨t,if strict then .undef else .object global,some i,none,none⟩
  | .construct _ out xs localName =>
    let (id,s) := h.allocate normalObject
    let (i,t) := arguments s xs
    match localName with
    | none => ⟨t,.object id,some i,none,some (out,BoundForward.baseResult id .undef)⟩
    | some x =>
      let (j,u) := t.allocate normalObject
      ⟨u,.object id,some i,some (x,j),some (out,BoundForward.baseResult id (.object j))⟩

def exit (f : Frame) (h : Store) :=
  match f.output with
  | none => h
  | some (x,i) => bindName h x (.object i)

def receiver (f : Frame) : Receiver → Option V
  | .nullish d => some (.primitive d)
  | .current => some f.self
  | .binding x =>
    match f.localVar with
    | some (y,j) => if x == y then some (.object j) else none
    | none => DescriptorScripts.lookup f.heap x

def supply (f : Frame) (h : Store) : Supply → Option (V × Store)
  | .primitive v => some (.primitive v,h)
  | .array constructorForm items => do
    let xs := actuals items
    let obj ← if constructorForm then Arrays.construct (some arrayProto) xs
      else Arrays.literal (some arrayProto) (xs.map some)
    let (i,t) := h.allocate obj
    return (.object i,t)
  | .outerArgs => do return (.object (← f.args),h)
  | .carried items =>
    let (i,t) := arguments h items
    some (.object i,t)

def supplies (f : Frame) (h : Store) : List Supply → Option (List V × Store)
  | [] => some ([],h)
  | op :: rest => do
    let (v,t) ← supply f h op
    let (vs,u) ← supplies f t rest
    return (v::vs,u)

inductive Evaluated (f : Frame) : Store → List Supply → List V → Store → Prop where
  | done : Evaluated f h [] [] h
  | next : supply f h op = some (v,t) → Evaluated f t rest vs u →
      Evaluated f h (op::rest) (v::vs) u

theorem supplied_iff {f h ops vs t} :
    supplies f h ops = some (vs,t) ↔ Evaluated f h ops vs t := by
  induction ops generalizing vs t h with
  | nil =>
    constructor
    · intro eq; cases eq; exact .done
    · intro proof; cases proof; rfl
  | cons op rest ih =>
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,step,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨xs,u⟩,tail,eq⟩ := Assign.bind_some_iff.mp more
      cases eq
      exact .next step (ih.mp tail)
    · intro proof
      cases proof with
      | next step tail =>
        exact Assign.bind_some_iff.mpr ⟨_,step,Assign.bind_some_iff.mpr ⟨_,ih.mpr tail,rfl⟩⟩

def request : Bool → List V → Option FunctionDispatch.Request
  | false,vs => some (.call vs)
  | true,[v] => some (.apply v)
  | _,_ => none

theorem call_single (i : ObjectId) : request false [.object i] = some (.call [.object i]) := rfl
theorem apply_like (i : ObjectId) : request true [.object i] = some (.apply (.object i)) := rfl

end JsProof.Test262.ForwardArguments
