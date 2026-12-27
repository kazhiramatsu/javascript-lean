import Test262SuperCallsRead

/-!
Specialize SuperCall to actual heap nodes and lexical slots. The lookup
reads the constructor's internal prototype. Only the declared superclass
and a deliberately non-constructible global method may be reached.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

inductive Why where
  | reference | type | raised (err : V) | unsupported
  deriving Repr

inductive Arguments where
  | given (values : List V)
  | mark
  | thrower (fn err : V)

inductive Body where
  | empty | capture
  | custom (obj : ObjectId)
  | raise (err : V)

structure Plan where
  child : Layout
  parent : ObjectId
  target : ObjectId
  args : Arguments
  body : Body
  parse : Option ObjectId := none
  origin : ProtoRealm.Origin := .current
  fallback : ObjectId := ObjectBox.Brand.ordinary.prototype

abbrev Answer (A : Type) := SuperCall.Reply World Why A
abbrev Receipt := SuperCall.Receipt World Why ObjectId

def Arguments.evaluate (h : World) : Arguments → Answer (List V)
  | .given vs => (.ok vs,h)
  | .mark => (.ok [flag true],put h "evaluatedArg" (flag true))
  | .thrower fn err =>
    match SuperErrors.thrower fn err h with
    | some (.throwValue e,t) => (.error (.raised e),t)
    | _ => (.error .unsupported,h)

def Body.run (h : World) (self : ObjectId) (args : List V) (target : ObjectId) :
    Body → Answer ObjectId
  | .empty => (.ok self,h)
  | .custom o => (.ok o,h)
  | .raise e => (.error (.raised e),h)
  | .capture =>
    let (id,t) := h.allocate (Objects.Arguments.visible ObjectBox.Brand.ordinary.prototype args)
    let w := put (put t "thisValue" (.object self)) "args" (.object id)
    (.ok self,put w "actualNewTarget" (.object target))

def parseMethod : Properties.Method := ⟨["Number"],"parseInt","parseInt",2⟩

theorem parseInt_binding :
    Constructors.Binds (Properties.standard "Number") ["Number","parseInt"] parseMethod ∧
    Properties.intrinsicArity "parseInt" = some 2 ∧
    ¬ Constructors.Constructible (.method parseMethod) :=
  ⟨rfl,rfl,fun impossible => by cases impossible⟩

def Plan.lookup (p : Plan) (h : World) : Answer ObjectId :=
  match h.node p.child.ctor with
  | some {prototype := some fn,..} =>
    if fn == p.parent || decide (some fn = p.parse) then (.ok fn,h)
    else (.error .unsupported,h)
  | _ => (.error .unsupported,h)

def Plan.constructor (p : Plan) (fn : ObjectId) :=
  if fn == p.parent then Constructors.isConstructor .ordinary
  else Constructors.isConstructor (.method parseMethod)

def Plan.proto (p : Plan) (h : World) (target : ObjectId) : Option ObjectId := do
  guard (decide (p.target = target))
  let value ← ObjectBox.read h target (key "prototype")
  let actor : ProtoRealm.Actor := ⟨p.origin,value⟩
  match actor.choose .object with
  | .supplied id => some id
  | .intrinsic origin .object =>
    guard (decide (origin = p.origin))
    return p.fallback
  | _ => none

def Plan.construct (p : Plan) (h : World) (fn : ObjectId) (args : List V)
    (target : ObjectId) : Answer ObjectId :=
  if fn == p.parent then
    match p.proto h target with
    | none => (.error .unsupported,h)
    | some proto =>
      let (self,t) := h.allocate {prototype := some proto}
      p.body.run t self args target
  else (.error .unsupported,h)

def bindThis (h : World) (self : ObjectId) : Answer Unit :=
  if (ObjectBox.lookup h Delete.thisName).isSome then (.error .reference,h)
  else (.ok (),put h Delete.thisName (.object self))

def Plan.ops (p : Plan) : SuperCall.Ops World Why ObjectId (List V) ObjectId where
  lookup := p.lookup
  arguments h := p.args.evaluate h
  constructor := p.constructor
  typeError := .type
  construct := p.construct
  bindThis := bindThis
  elements h _ := (.ok (),h)

def Plan.run (p : Plan) (h : World) := SuperCall.run p.ops p.target h
def Plan.Executes (p : Plan) (h : World) := SuperCall.Evaluates p.ops p.target h

theorem executes_iff {p : Plan} {h : World} {out : Receipt} :
    p.run h = out ↔ p.Executes h out := SuperCall.run_iff

theorem already_bound {h : World} {old : V} (ready : ObjectBox.lookup h Delete.thisName = some old)
    (self : ObjectId) : bindThis h self = (.error .reference,h) := by
  rw [bindThis,ready];rfl

theorem success {p : Plan} {h w : World} {self : ObjectId}
    (ok : p.Executes h (.normal self,w)) :
    ∃ fn t vs u b, p.lookup h = (.ok fn,t) ∧ p.args.evaluate t = (.ok vs,u) ∧
      p.constructor fn = true ∧ p.construct u fn vs p.target = (.ok self,b) ∧
      bindThis b self = (.ok (),w) ∧ ObjectBox.lookup w Delete.thisName = some (.object self) := by
  cases ok with
  | normal a b c d e f =>
    dsimp only [Plan.ops] at e f
    cases f
    refine ⟨_,_,_,_,_,a,b,c,d,e,?_⟩
    unfold bindThis at e
    split at e
    · cases e
    · cases e
      rfl

theorem target_forwarded {p : Plan} {h u : World} {fn self : ObjectId} {vs : List V}
    (ok : p.construct h fn vs p.target = (.ok self,u)) :
    ∃ proto, p.proto h p.target = some proto ∧
      p.body.run (h.allocate {prototype := some proto}).2 h.nodes.length vs p.target =
        (.ok self,u) := by
  unfold Plan.construct at ok
  split at ok
  · split at ok
    · cases ok
    · next proto found => exact ⟨proto,found,ok⟩
  · cases ok
end JsProof.Test262.SuperCalls
