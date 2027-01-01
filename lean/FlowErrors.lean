import FlowProxyOwn
import ObjectErrorText
import Test262ErrorCauseInstall

/-!
Native error instances share the descriptors and conversion order of
the Test262 error clients. The internal error brand survives prototype
changes. Opaque host diagnostics cannot supply a result for a proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Errors
open Objects
open Test262.ErrorCause (causeKey)
open Values (Text)

def tagged (h : Heap) : Val → Bool
  | .object i => (errorAt h i).isSome
  | _ => false

def allocate (h : Heap) (proto : Nat) (implicitMessage : Bool) : Heap :=
  {(h.allocate {prototype := some proto}).2 with extra :=
    {h.extra with errors := (h.nodes.length,implicitMessage) :: h.extra.errors}}

def codec : Strings.Codec where
  number := Test262.NumberText.render
  big := fun n => some (ascii (toString n))
  parse := Test262.NumericText.toNumber

def render (m : Module) (v : Val) : Action Text :=
  Act.bind (SourceConversion.primitive m (some .string) v) fun x =>
    match codec.asText x with
    | some out => .done (Proxy.lift out)
    | none => .blocked "error text coercion"

def field (m : Module) (i : Nat) (k : Key) (fallback : Text) : Action Text :=
  Act.bind (Act.readAt m i k) fun v =>
    if v = .undef then Act.pure fallback else render m v

def display (m : Module) : Val → Action Val
  | .object i =>
    Act.bind (field m i ErrorText.nameKey ErrorText.defaultName) fun name =>
    Act.bind (field m i ErrorText.messageKey []) fun msg =>
      let result := ErrorText.join name msg
      if Objects.Strings.allowed result then Act.pure (text result)
      else .blocked "error string length"
  | _ => Act.stop .typeError

/-- Use the fresh-object definition from the Test262 InstallErrorCause
judgment for both message and cause. No inherited setter can run here. -/
def define (i : Nat) (k : Key) (v : Val) : Action Unit :=
  .read fun s =>
    match Test262.ErrorCause.define i k v s.heap with
    | some (.normal (),h) => .write {s with heap := h} (Act.pure ())
    | _ => .blocked "invalid error field"

def message (m : Module) (i : Nat) (v : Val) : Action Unit :=
  if v = .undef then Act.pure () else
    Act.bind (render m v) fun msg => define i ErrorText.messageKey (text msg)

/-- A proxy can replace a getter or throw between HasProperty and Get.
Both operations are performed on the options object. -/
def cause (m : Module) (i : Nat) : Val → Action Unit
  | .object j =>
    Act.bind (.send (.intercept j (.has causeKey))) fun found =>
      if truth found then
        Act.bind (Act.readAt m j causeKey) (define i causeKey)
      else Act.pure ()
  | _ => Act.pure ()

def fields (m : Module) (i : Nat) (args : List Val) : Action Val :=
  Act.bind (message m i (args.headD .undef)) fun _ =>
  Act.bind (cause m i (args.tail.headD .undef)) fun _ => Act.pure (.object i)

def create (m : Module) (proto : Nat) (args : List Val) : Action Val :=
  .read fun s =>
    if Proxy.compactFunction m s.heap proto then .blocked "prototype is a function"
    else if (s.heap.node proto).isSome then
      .write {s with heap := allocate s.heap proto false} (fields m s.heap.nodes.length args)
    else .blocked "missing error prototype"

def construct (m : Module) (k : ErrorKind) (nt : Nat) (args : List Val) : Action Val :=
  Act.bind (Act.readAt m nt (key "prototype")) fun
    | .object p => create m p args
    | _ => create m (Module.errorProto m k) args

/-- The tagged abrupt result becomes an object at its first observable
binding. A catch without a parameter cannot observe the fresh identity.
An explicit throw or rethrow goes through the value branch instead. -/
def handle (m : Module) (k : ErrorKind) (name : Option String) (after : Action Unit) :
    Action Unit :=
  match name with
  | none => Act.scope [] after
  | some x => .read fun s =>
    let v : Val := .object s.heap.nodes.length
    .write {s with heap := allocate s.heap (Module.errorProto m k) true}
      (Act.scope [⟨x,v,true⟩] after)

end JsProof.Flow.Errors
