import Test262SuperErrorsRead

/-!
Constructor identity and home-object setup for a restricted ordinary realm.
Object.freeze and the prototype update operate on the actual method receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperErrors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Host Scope Name)
open JsProof.Test262.Runtime (Lexeme)

def typeCtor := AssignmentVariable.initial.nodes.length
def testCtor := typeCtor + 2

def initial : World :=
  let (type,t) := ObjectBox.generated AssignmentVariable.initial .undef
  let (test,u) := ObjectBox.generated t .undef
  put (put (put u "TypeError" type) "Test262Error" test) "ReferenceError" (.object CompoundEnv.ctor)

def fresh (h : World) (ctor : ObjectId) : Option (V × World) := do
  let .object proto ← ObjectBox.read h ctor (key "prototype") | none
  let (id,t) := h.allocate {prototype := some proto}
  return (.object id,t)

def catchError (h : World) : Objects.Completion V → Option (V × World)
  | .normal _ => none
  | .typeError => fresh h typeCtor
  | .throwValue err => some (err,h)

def byConstructor (h : World) (err : V) (name : String) : Bool :=
  match err with
  | .object id =>
    decide (ObjectBox.typeof h err = str "object") &&
      match ObjectBox.lookup h name with
      | some (.object ctor) => decide (ObjectBox.read h id (key "constructor") = some (.object ctor))
      | _ => false
  | _ => false

def Expected.agrees (h : World) (err : V) (thrown : Option V) : Expected → Bool
  | .reference => byConstructor h err "ReferenceError"
  | .type => byConstructor h err "TypeError"
  | .identity => decide (thrown = some err)

theorem constructor_check {h : World} {err : V} {name : String}
    (ok : byConstructor h err name = true) :
    ∃ id ctor, err = .object id ∧ ObjectBox.typeof h err = str "object" ∧
      ObjectBox.lookup h name = some (.object ctor) ∧
      ObjectBox.read h id (key "constructor") = some (.object ctor) := by
  cases err <;> try cases ok
  unfold byConstructor at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨kind,found⟩ := ok
  cases lookup : ObjectBox.lookup h name with
  | none => rw [lookup] at found; cases found
  | some val =>
    rw [lookup] at found
    cases val <;> try cases found
    exact ⟨_,_,rfl,of_decide_eq_true kind,rfl,of_decide_eq_true found⟩

theorem identity_check {h : World} {err : V} {thrown : Option V}
    (ok : Expected.identity.agrees h err thrown = true) : thrown = some err :=
  of_decide_eq_true ok

def home (host : Host) (nullBase : Bool) (h : World) : Option (ObjectId × World) := do
  match host with
  | .cls =>
    let (cls,t) := declare h none
    if !nullBase then return (cls.prototype,t)
    let proto ← t.node cls.prototype
    return (cls.prototype,t.setNode cls.prototype {proto with prototype := none})
  | .literal => return h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}

def modify (host : Host) (nullBase : Bool) (id : ObjectId) (h : World) : Option World := do
  match host,nullBase with
  | .literal,true =>
    let (.normal v,t) ← Prototypes.objectSet Proxies.inert h (.object id) (.primitive .null) | none
    guard (decide (v = .object id))
    return t
  | _,_ => return h

def frame (host : Host) (nullBase strict : Bool) (h : World) : Option (Scope × World) := do
  let (id,t) ← home host nullBase h
  let (method,u) ← SuperMethod.install host t id
  let w ← modify host nullBase id u
  let s ← SuperMethod.enter (host.strict strict) w id id method
  return (s,w)

theorem entered {host : Host} {nullBase strict : Bool} {h w : World} {s : Scope}
    (ok : frame host nullBase strict h = some (s,w)) :
    s.home = s.self ∧ s.strict = host.strict strict ∧
    ∃ method, ObjectBox.read w s.self (key "method") = some (.object method) ∧
      w.node method = some (ObjectBox.functionObject 0) := by
  unfold frame at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,call,done⟩ := unpack ok
  cases done
  obtain ⟨rfl,_,resolved,fn⟩ := SuperMethod.entered call
  exact ⟨rfl,rfl,_,resolved,fn⟩
end JsProof.Test262.SuperErrors
