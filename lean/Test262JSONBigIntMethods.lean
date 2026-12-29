import Test262JSONBigIntState

/-! Define the hook on its actual prototype, either by ordinary
assignment or by defining the nonenumerable getter. The strict
getter returns a lexical arrow. Its private identity is reserved
before the single root visit and is exposed only when called. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONBigInt
open Objects
open Values (Text)
open GeneratorMeta (V ascii)
open BigIntMethod (Origin)
open Objects.Assign (bind_some_iff)

abbrev hookKey : Key := .string JSONWrite.field

def method (s : State) (body : Hook) : ObjectId × State :=
  let (id,t) := s.allocate (Reviver.fresh 0)
  (id,{t with extra := {t.extra with hooks := (id,body)::t.extra.hooks}})

def lookup (s : State) (id : ObjectId) : Option Hook :=
  (s.extra.hooks.find? fun p => decide (p.1 = id)).map Prod.snd

theorem bound (s : State) (body : Hook) :
    let (id,t) := method s body
    lookup t id = some body ∧ s.node id = none := by
  dsimp only [method]
  refine ⟨?_,Heap.allocate_fresh s _⟩
  dsimp only [lookup]
  rw [List.find?_cons,decide_eq_true (Eq.refl _)]
  rfl

def accessor (id : ObjectId) : Objects.Properties.Fields := {getter := some (some id)}

def install (s : State) (origin : Origin) (body : Hook) : Option State := do
  let (id,t) := method s body
  let i := proto origin
  match body with
  | .strictGetter =>
    let (.normal (.object _),u) ←
      Objects.Properties.applyOne .object t i hookKey (accessor id) | none
    return u
  | _ =>
    let (.normal true,u) ← Objects.set JSONReviver.noGetters t i hookKey (.object id)
      (.object i) t.nodes.length | none
    return u

inductive Installed (s : State) (origin : Origin) (body : Hook) : State → Prop where
  | byGetter : body = .strictGetter → method s body = (fn,t) →
      Objects.Properties.Applies .object t (proto origin) hookKey (accessor fn)
        (.normal (.object result),u) → Installed s origin body u
  | byAssignment : body ≠ .strictGetter → method s body = (fn,t) →
      Objects.Set JSONReviver.noGetters t (proto origin) hookKey (.object fn) (.object (proto origin))
        t.nodes.length (.normal true,u) → Installed s origin body u

theorem installed {s origin body t} (ok : install s origin body = some t) :
    Installed s origin body t := by
  unfold install at ok
  cases body with
  | strictGetter =>
    obtain ⟨⟨answer,u⟩,put,last⟩ := bind_some_iff.mp ok
    cases answer with
    | normal v =>
      cases v with
      | object i =>
        cases last
        exact .byGetter rfl rfl (Objects.Properties.applyOne_iff.mp put)
      | _ => cases last
    | _ => cases last
  | display | mark =>
    obtain ⟨⟨answer,u⟩,put,last⟩ := bind_some_iff.mp ok
    cases answer with
    | normal ok =>
      cases ok with
      | true =>
        cases last
        exact .byAssignment (by intro f; cases f) rfl (Objects.set_iff.mpr put)
      | false => cases last
    | _ => cases last

def captured (s : State) (reserved : ObjectId) (receiver : V) : State :=
  {s with extra := {s.extra with
    captures := (reserved,receiver)::s.extra.captures
    events := .getter receiver :: s.extra.events}}

-- All accessors admitted by install are the literal strict getter.
def getter (reserved : ObjectId) : Calls Info := fun _ receiver _ s =>
  (.normal (.object reserved),captured s reserved receiver)

def base (s : State) : V → Option (ObjectId × State)
  | .primitive (.big z) => some (box .current s z)
  | .object i => some (i,s)
  | _ => none

def getV (reserved : ObjectId) (s : State) (receiver : V) (k : Text) :
    Option (Outcome Info V) := do
  let (i,t) ← base s receiver
  Objects.get (getter reserved) t i (.string k) receiver t.nodes.length

theorem primitive_get {reserved s z k out}
    (ok : getV reserved s (.primitive (.big z)) k = some out) :
    ∃ i t, Boxing.Executes (realm .current) s .call (.primitive (.big z))
      ⟨.normal i,t,[.box (.primitive (.big z)) (.normal i)]⟩ ∧
      Get (getter reserved) t i (.string k) (.primitive (.big z)) t.nodes.length out :=
  ⟨_,_,(boxed s .current z).1,Objects.get_iff.mpr ok⟩

theorem reference_get {reserved s id k out}
    (ok : getV reserved s (.object id) k = some out) :
    Get (getter reserved) s id (.string k) (.object id) s.nodes.length out :=
  Objects.get_iff.mpr ok

theorem lexical {reserved s i owner fn setter e c receiver}
    (found : Objects.search s i hookKey s.nodes.length =
      some (some ⟨owner,.accessor (some fn) setter e c⟩)) :
    Get (getter reserved) s i hookKey receiver s.nodes.length
      (.normal (.object reserved), captured s reserved receiver) := by
  apply Objects.get_iff.mpr
  rw [Objects.get,found]
  rfl

end JsProof.Test262.JSONBigInt
