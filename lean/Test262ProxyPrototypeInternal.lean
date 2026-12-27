import Test262ProxyPrototypeAction

/-!
Proxy internal methods in ECMA-262 (2025) §§10.5.1–10.5.4.
Target queries use the state left by the previous callback. A false
set or prevent result bypasses even an abrupt target query.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def asFlag : V → Option Bool
  | .primitive (.flag b) => some b
  | _ => none

def prototypeCheck (next : Machine) (s : World) (target : ObjectId)
    (m : Method) (proposal answer : V) : Option Action := do
  let status ← next s target .extensible
  proceed status fun v t => do
    if ← asFlag v then return ok t answer
    let current ← next t target .get
    proceed current fun actual final =>
      if actual = proposal then some (ok final answer)
      else some (bad final (.inconsistent m))

def extensibleCheck (next : Machine) (s : World) (target : ObjectId)
    (m : Method) (required result : Bool) : Option Action := do
  let status ← next s target .extensible
  proceed status fun v t => do
    if (← asFlag v) == required then return ok t (flag result)
    return bad t (.inconsistent m)

def validate (next : Machine) (target : ObjectId) (q : Query) (answer : V) (s : World) :
    Option Action :=
  match q with
  | .get =>
    if (asProto answer).isSome then prototypeCheck next s target .get answer answer
    else some (bad s .invalidPrototype)
  | .set proto =>
    if Properties.truthy answer then
      prototypeCheck next s target .set (fromProto proto) (flag true)
    else some (ok s (flag false))
  | .extensible =>
    let claim := Properties.truthy answer
    extensibleCheck next s target .extensible claim claim
  | .prevent =>
    if Properties.truthy answer then extensibleCheck next s target .prevent false true
    else some (ok s (flag false))

inductive Path where
  | ordinary
  | forward (target : ObjectId)
  | getter (handler : ObjectId)
  | invoke (link : Link) (cb : Callback)
  deriving Repr

def findTrap : Handler → Method → Trap
  | [],_ => .missing
  | (x,t)::rest,m => if x = m then t else findTrap rest m

def select (s : World) (i : ObjectId) (q : Query) : Option Path := do
  let some link := s.link i | return .ordinary
  let h ← find link.handler s.handlers
  match findTrap h q.method with
  | .missing | .absent _ => return .forward link.target
  | .getterThrows => return .getter link.handler
  | .method cb => return .invoke link cb

def raisedGetter (s : World) (i h : ObjectId) (q : Query) : Action :=
  (.abrupt (.getter q.method),[.getter i h q.method],s)

def layer (next : Machine) (s : World) (i : ObjectId) (q : Query) : Option Action := do
  match ← select s i q with
  | .ordinary => direct s i q
  | .forward target => next s target q
  | .getter h => return raisedGetter s i h q
  | .invoke link cb =>
    let result ← call s i link q cb
    proceed result (validate next link.target q)

inductive Layer (next : Machine) (s : World) (i : ObjectId) (q : Query) : Action → Prop where
  | ordinary : select s i q = some .ordinary → direct s i q = some out →
    Layer next s i q out
  | forward : select s i q = some (.forward target) → next s target q = some out →
    Layer next s i q out
  | getter : select s i q = some (.getter h) → Layer next s i q (raisedGetter s i h q)
  | abrupt : select s i q = some (.invoke link cb) →
    call s i link q cb = some (.abrupt e,es,t) → Layer next s i q (.abrupt e,es,t)
  | returned : select s i q = some (.invoke link cb) →
    call s i link q cb = some (.normal answer,es,t) →
    validate next link.target q answer t = some response →
    Layer next s i q (prepend es response)

theorem layer_iff {next s i q out} :
    layer next s i q = some out ↔ Layer next s i q out := by
  constructor
  · intro ok
    rw [layer] at ok
    obtain ⟨path,chosen,ok⟩ := unpack ok
    cases path with
    | ordinary => exact .ordinary chosen ok
    | forward => exact .forward chosen ok
    | getter => cases ok; exact .getter chosen
    | invoke link cb =>
      obtain ⟨⟨result,es,t⟩,trapped,ok⟩ := unpack ok
      cases result with
      | abrupt => cases ok; exact .abrupt chosen trapped
      | normal =>
        rw [proceed] at ok
        obtain ⟨_,checked,ok⟩ := unpack ok
        cases ok; exact .returned chosen trapped checked
  · intro ok
    rw [layer]
    cases ok with
    | ordinary chosen res | forward chosen res => exact repack chosen res
    | getter chosen => exact repack chosen rfl
    | abrupt chosen trapped => refine repack chosen ?_; exact repack trapped rfl
    | returned chosen trapped checked =>
      refine repack chosen ?_; refine repack trapped ?_
      rw [proceed]; exact repack checked rfl

def drive : Nat → Machine
  | 0 => fun _ _ _ => none
  | fuel+1 => layer (drive fuel)

def runMethod (s : World) : ObjectId → Query → Option Action :=
  drive (s.links.length + 1) s

abbrev Executed (s : World) (i : ObjectId) (q : Query) (out : Action) : Prop :=
  Layer (drive s.links.length) s i q out

theorem runMethod_iff {s i q out} : runMethod s i q = some out ↔ Executed s i q out :=
  layer_iff
end JsProof.Test262.ProxyPrototype
