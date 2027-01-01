import FlowConstruct
import FlowObject
import FlowOrdinaryFunction

/-!
ClassDefinitionEvaluation builds the two prototype chains separately.
Computed names are evaluated once in the enclosing execution context.
Initializers remain syntax until a class or instance receives its fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Heritage
open Objects (Object)
open Objects.Properties (Fields)

structure Parent where
  protoParent : Option Nat
  ctorParent : Nat
  derived : Bool

/-- Extending null still selects derived code. The function side starts
at the non-constructible Function.prototype in both default cases. -/
def resolve (m : Module) : Val → Action Parent
  | .primitive .null => Act.pure ⟨none,Module.functionProto m,true⟩
  | .object id =>
    Act.bind (Construction.checked m id id) fun _ =>
    Act.bind (Act.readAt m id (key "prototype")) fun
      | .primitive .null => Act.pure ⟨none,id,true⟩
      | .object proto => .read fun s =>
        if (Module.callableIn m s.heap proto).isSome then .blocked "function as instance prototype"
        else Act.pure ⟨some proto,id,true⟩
      | _ => Act.stop .typeError
  | _ => Act.stop .typeError

def heritage (m : Module) : Option (Action Val) → Action Parent
  | none => Act.pure ⟨some 0,Module.functionProto m,false⟩
  | some p => Act.bind p (resolve m)

def surface (parent : Parent) (ps : List String) (display : Option Values.Text) (id : Nat) :
    Object :=
  let ctor := {Closure.surface ps display with prototype := some parent.ctorParent}
  ctor.put (key "prototype") (.data (.object (id + 1)) false false false)

def pair (parent : Parent) (ps : List String) (display : Option Values.Text) : Action Nat :=
  .read fun s =>
    let id := s.heap.nodes.length
    let heap := (s.heap.allocate (surface parent ps display id)).2
    let proto := {Closure.prototype id with prototype := parent.protoParent}
    .write {s with heap := (heap.allocate proto).2} (Act.pure id)

def descriptor (id : Nat) : MethodKind → Fields
  | .plain => {value := some (.object id),writable := some true,
               enumerable := some false,configurable := some true}
  | .getter => {getter := some (some id),enumerable := some false,configurable := some true}
  | .setter => {setter := some (some id),enumerable := some false,configurable := some true}

def method (m : Module) (home : Nat) (k : Key) (kind : MethodKind)
    (ps : List String) (body : List Stmt) : Action Val :=
  Act.bind (Closure.createMethod home k kind ps body) fun
    | .object fn => Defs.install m home k (descriptor fn kind)
    | _ => .blocked "invalid class method"

abbrev Member := Bool × Action Val × Expr

def collect (m : Module) (id : Nat) (data : ClassData) (staticSide : Bool)
    (k : Key) : Expr → Action ClassData
  | .method kind ps body =>
    let home := if staticSide then id else data.prototype
    Act.bind (method m home k kind ps body) fun _ => Act.pure data
  | init =>
    let name := match k with | .string units => some units | .symbol _ => none
    let field := (k,init.named name)
    if staticSide then Act.pure {data with statics := field :: data.statics}
    else Act.pure {data with fields := field :: data.fields}

def defineMembers (m : Module) (id : Nat) (data : ClassData) : List Member → Action ClassData
  | [] => Act.pure {data with fields := data.fields.reverse,statics := data.statics.reverse}
  | (side,p,init) :: more =>
    Act.bind p fun raw =>
    Act.bind (Act.toKey raw) fun k =>
    Act.bind (collect m id data side k init) fun next => defineMembers m id next more

/-- All methods, computed names and field lists are present before the
class binding is initialized. The static initializers can call new. -/
def save (s : World) (id : Nat) (ps : List String) (body : List Stmt)
    (display : Option Values.Text) (data : ClassData) : World :=
  let shared := Env.share s.frames s.heap.extra.cells
  let ctor : Closure := ⟨ps,body,display,.undef,shared.1,.classCtor data⟩
  let extra := {s.heap.extra with
    closures := (id,ctor) :: s.heap.extra.closures
    cells := shared.2}
  {s with heap := {s.heap with extra},frames := shared.1}

def initName (id : Nat) : Option String → Action Unit
  | none => Act.pure ()
  | some x => Act.initLexical x (.object id)

def initFields (id target : Nat) (staticSide : Bool) : Action Val :=
  Act.bind (.send (.fields id target staticSide)) fun _ => Act.pure (.object target)

def define (m : Module) (inner : Option String) (display : Option Values.Text)
    (explicit : Option (List String × List Stmt)) (parent : Option (Action Val))
    (members : List Member) : Action Val :=
  let reserve := match inner with
    | none => Act.pure ()
    | some x => Act.reserve false x
  let (ps,body) := explicit.getD ([],[])
  Act.scope [] <| Act.bind reserve fun _ =>
    Act.bind (heritage m parent) fun base =>
    Act.bind (pair base ps display) fun id =>
    Act.bind (defineMembers m id ⟨id+1,base.derived,explicit.isNone,[],[]⟩ members) fun data =>
      .read fun s => .write (save s id ps body display data) <|
        Act.bind (initName id inner) fun _ =>
        if data.statics.isEmpty then Act.pure (.object id) else initFields id id true

end JsProof.Flow.Heritage
