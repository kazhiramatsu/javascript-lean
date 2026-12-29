import Test262StackProxyRealm

/-!
Invoke the selected user methods with the captured handler and target. Forward own-descriptor operations via FromPropertyDescriptor and ToPropertyDescriptor. The define trap receives the actual plain descriptor object it logs and passes to Reflect.defineProperty. The other write variant updates the target directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProxy
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open StackAccess (V key home start)
open JsProof.Objects.Proxies (Method Link)
open JsProof.Objects.Properties (Fields Field)

open JsProof.Objects.Proxies.Forward (ordinaryLookup)
open JsProof.Objects.Proxies.Forward.Mutations (API)

def reflectOwn (h : World) (target : ObjectId) (k : Key) :
    Option (Outcome History (Option Descriptor)) := do
  let r ← IntrinsicOwn.getOwnDescriptor h target 0 k
  r.bind fun x t => do
    match x with
    | .primitive .undef => return (.normal none,t)
    | .object _ =>
      let rest ← Objects.Properties.toDescriptor hooks t 2 x
      return rest.map (fun d => some d.complete)
    | _ => none

def report (p : Setup) (h : World) (f owner target : ObjectId) (k : Key) :
    Option (Outcome History (Option Descriptor)) := do
  guard (f = p.fn .own ∧ owner = p.owner ∧ target = p.target)
  match p.action with
  | .sudden => some (raise h)
  | .logDefine | .logWrite | .acknowledge => reflectOwn (record h (.own owner k)) target k
  | _ => none

def redefine (h : World) (target : ObjectId) (k : Key) (id : ObjectId) :
    Option (Outcome History Bool) := do
  let converted ← Objects.Properties.toDescriptor hooks h 2 (.object id)
  converted.bind fun d t => Integrity.ordinary.define t target k d

def edit (p : Setup) (h : World) (f owner target : ObjectId) (k : Key) (d : Fields) :
    Option (Outcome History Bool) := do
  guard (f = p.fn .define ∧ owner = p.owner ∧ target = p.target)
  let (id,t) := h.allocate (← fromFields d)
  match p.action with
  | .sudden => some (raise t)
  | .reject => some (.normal false,t)
  | .logDefine => redefine (record t (.define owner k id)) target k id
  | _ => none

def call (p : Setup) (h : World) (f : ObjectId) (owner : V) (args : List V) :
    Option (Outcome History V) := do
  let [.object target,.primitive (.text field),v,.object receiver] := args | none
  guard (f = p.fn .write ∧ owner = .object p.owner ∧ target = p.target ∧ receiver = p.proxy)
  let k := Key.string field
  match p.action with
  | .sudden => some (raise h)
  | .reject => some (.normal (bool false),h)
  | .acknowledge => some (.normal (bool true),record h (.write p.owner k v))
  | .logWrite =>
    let t := record h (.write p.owner k v)
    let (.normal true,u) ← Objects.set inert t target k v (.object target) t.nodes.length | none
    return (.normal (bool true),u)
  | _ => none

def ops (p : Setup) : API History :=
  { links := links p
    select := select p
    erase := fun _ _ => none
    accessors := inert
    call := call p
    report := report p
    edit := edit p
    direct := fun h i k d => Integrity.ordinary.define h i k d }

def invoke (p : Setup) (h : World) (v : Text) :=
  P.apply (ops p) 2 h (.object p.proxy) (text v)

theorem invoke_iff : invoke p h v = some out ↔ P.Applied (ops p) 2 p.proxy (text v) h out :=
  P.applied_iff

theorem throughOwn (p : Setup) (ne : p.proxy ≠ home) (h : World) (v : Text)
    (result : Proxies.Forward.Mutations.own (ops p) 2 key h p.proxy = some (.throwValue err,t)) :
    invoke p h v = some (.throwValue err,t) :=
  invoke_iff.mpr (.abrupt ne (Proxies.Forward.Mutations.reported_iff.mp result))

theorem throughDefine (p : Setup) (ne : p.proxy ≠ home) (h : World) (v : Text)
    (first : Proxies.Forward.Mutations.own (ops p) 2 key h p.proxy = some (.normal none,u))
    (second : Proxies.Forward.Mutations.define (ops p) 2 key (P.desc (text v)) u p.proxy = some out) :
    invoke p h v = some (strictResult .undef out) :=
  invoke_iff.mpr (.next ne (Proxies.Forward.Mutations.reported_iff.mp first)
    (.create (Proxies.Forward.Mutations.defined_iff.mp second)))

theorem throughSet (p : Setup) (ne : p.proxy ≠ home) (h : World) (v : Text)
    (first : Proxies.Forward.Mutations.own (ops p) 2 key h p.proxy = some (.normal (some d),u))
    (second : Proxies.Forward.Mutations.write (ops p) 2 2 p.proxy key (text v) u p.proxy = some out) :
    invoke p h v = some (strictResult .undef out) :=
  invoke_iff.mpr (.next ne (Proxies.Forward.Mutations.reported_iff.mp first)
    (.write (Proxies.Forward.Mutations.write_iff.mp second)))

end JsProof.Test262.StackProxy
