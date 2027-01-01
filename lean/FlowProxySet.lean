import FlowProxyKeys
import FlowDelete

/-!
OrdinarySetWithOwnDescriptor can reject without throwing. Reflect.set
retains that distinction even across a proxy. Setter calls and inherited
__proto__ writes still propagate their own abrupt completions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Descriptor)
open Act (bind pure)

def remove (m : Module) (i : Nat) (k : Key) (strict : Bool) : Action Val :=
  through m i (key "deleteProperty") (fun base => .read fun s =>
    if diagnostics s.heap base k then .blocked "error diagnostic"
    else if Act.canDelete m s.heap base k then
      result strict (flag true) s (Objects.Deletion.remove s.heap base k)
    else .blocked "omitted own descriptor") fun f handler target =>
    bind (trap f handler target [keyValue k]) fun v =>
      if !truth v then answer strict (flag true) false
      else bind (mayHide m target k) fun _ => pure (flag true)

def reflectData (m : Module) (k : Key) (v : Val) : Val → Action Val
  | .object i => receiver m i k v false
  | _ => pure (flag false)

def reflectDescriptor (m : Module) (k : Key) (v recv : Val) : Descriptor → Action Val
  | .data _ true .. => reflectData m k v recv
  | .data _ false .. | .accessor _ none .. => pure (flag false)
  | .accessor _ (some setter) .. =>
    bind (.send (.invoke setter recv [v])) fun _ => pure (flag true)

def legacyWrite (m : Module) (s : World) (v : Val) : Val → Action Val
  | .primitive .undef | .primitive .null => Act.stop .typeError
  | .object i =>
    if compactFunction m s.heap i then .blocked "function prototype"
    else bind (Act.changeProto m s i v) fun _ => pure (flag true)
  | _ => pure (flag true)

def reflectSet (m : Module) (k : Key) (v recv : Val) (base : Nat) : Action Val :=
  .read fun s =>
    if let some p := barrier s.heap base k then .send (.intercept p (.write k v recv false))
    else if enabled m s.heap base && Act.hiddenFunctionKey s.heap base k then
      match Act.extraProperty m s.heap base k with
      | some (some d) => reflectDescriptor m k v recv d
      | some none => reflectData m k v recv
      | none => .blocked "function property"
    else match Objects.search s.heap base k s.heap.nodes.length with
    | none => .blocked "invalid prototype path"
    | some (some hit) => reflectDescriptor m k v recv hit.descriptor
    | some none =>
      if k ≠ Objects.Prototypes.legacyKey then reflectData m k v recv
      else match Act.fromRoot m s.heap base k with
      | none => .blocked "invalid prototype path"
      | some false => reflectData m k v recv
      | some true => legacyWrite m s v recv

def write (m : Module) (i : Nat) (k : Key) (v recv : Val) (strict : Bool) : Action Val :=
  through m i (key "set") (fun base =>
    if strict then Act.superWriteAt m recv v base k else reflectSet m k v recv base)
    fun f handler target =>
      bind (trap f handler target [keyValue k,v,recv]) fun verdict =>
        if !truth verdict then answer strict v false
        else bind (own m target k) fun d =>
          if Objects.Proxies.honorsWrite v d then answer strict v true else Act.stop .typeError

end JsProof.Flow.Proxy
