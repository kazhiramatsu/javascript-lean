import FlowProxyOwn

/-!
InstanceofOperator and OrdinaryHasInstance use separate requests.
The well-known method can be an inherited accessor or a proxy trap.
A bound target gets a fresh method lookup even for a primitive subject.
Every prototype step runs in the previous step's output heap. A proxy
can produce arbitrarily long walks, including an infinite walk.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Instance

/-- GetPrototypeOf may call a trap, delegate to another proxy or throw. -/
def walk (current target : Nat) : Action Val :=
  Act.bind (.send (.intercept current .prototype)) fun
    | .primitive .null => Act.pure (flag false)
    | .object parent =>
      if parent = target then Act.pure (flag true)
      else .send (.instanceStep parent target)
    | _ => .blocked "invalid prototype result"

def inspect (m : Module) (ctor obj : Nat) : Action Val :=
  Act.bind (Act.readAt m ctor (key "prototype")) fun
    | .object target => .send (.instanceStep obj target)
    | _ => Act.stop .typeError

def ordinary (m : Module) (ctor subject : Val) : Action Val :=
  .read fun s =>
    match ctor with
    | .object i =>
      if Proxy.enabled m s.heap i then
        match boundAt s.heap i with
        | some b => .send (.instanceCheck b.target subject)
        | none =>
          match subject with
          | .object j => inspect m i j
          | _ => Act.pure (flag false)
      else Act.pure (flag false)
    | _ => Act.pure (flag false)

/-- GetMethod precedes the IsCallable fallback. A method on a
non-callable RHS is valid and is invoked with that exact receiver. -/
def check (m : Module) (i : Nat) (subject : Val) : Action Val :=
  Act.bind (Proxy.method m i hasInstanceKey) fun
    | some fn =>
      Act.bind (.send (.invoke fn (.object i) [subject])) fun result => Act.pure (flag (truth result))
    | none => .read fun s =>
      if Proxy.enabled m s.heap i then ordinary m (.object i) subject else Act.stop .typeError

def test (subject : Val) : Val → Action Val
  | .object ctor => .send (.instanceCheck ctor subject)
  | _ => Act.stop .typeError

/-- Only this immutable well-known property has a source shortcut.
A local binding (including an uninitialized one) takes precedence. -/
def symbol (m : Module) : Action Reference :=
  .read fun s =>
    match Module.reference m s "Symbol" with
    | none => Act.pure .hasInstanceSymbol
    | some none => Act.stop .referenceError
    | some (some v) => Act.pure (.member v (keyValue (key "hasInstance")))

end JsProof.Flow.Instance
