import FlowProxyKeys

/-!
Property definition on ordinary and proxy targets. Enumeration records
a key list before processing descriptor getters. Each subsequent lookup
observes the state returned by the previous conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)
open Objects.Properties (Field Fields Entries)

namespace Defs
open Act (bind pure)

def commit (m : Module) (i : Nat) (ds : Entries) : Action Val :=
  .read fun s =>
    if Proxy.exotic s.heap i then Proxy.commit m i ds
    else if i = 0 || Module.opaqueFunction m s.heap i then .blocked "intrinsic descriptor target"
    else if isArray s.heap i then
      if i = Module.arrayProto m && ds.any (fun p => Act.arrayIntrinsic p.1) then
        .blocked "intrinsic descriptor target"
      else ArrayStore.commit i ds
    else runHeap fun h => Objects.Properties.commit h i ds

def install (m : Module) (i : Nat) (k : Key) (d : Fields) : Action Val :=
  .read fun s =>
    if Proxy.exotic s.heap i then Proxy.install m i k d
    else if i = 0 && Act.hiddenRootKey k || Module.opaqueFunction m s.heap i then .blocked "intrinsic descriptor target"
    else if isArray s.heap i then
      if i = Module.arrayProto m && Act.arrayIntrinsic k then .blocked "intrinsic descriptor target"
      else ArrayStore.commit i [(k,d)]
    else runHeap fun h => Objects.Properties.applyOne .object h i k d

def one (m : Module) (target raw attrs : Val) : Action Val :=
  match target with
  | .object i => bind (Act.toKey raw) fun k => bind (toFields m attrs) (install m i k)
  | _ => Act.stop .typeError

def collect (m : Module) (src : Nat) : List Key → Action Entries
  | [] => pure []
  | k :: ks =>
    bind (Proxy.own m src k) fun own =>
      if own.any Descriptor.enumerable then
        bind (Act.readAt m src k) fun v =>
          bind (toFields m v) fun d =>
            bind (collect m src ks) fun tail => pure ((k,d)::tail)
      else collect m src ks

def many (m : Module) (target props : Val) : Action Val :=
  match target with
  | .object i =>
    bind (source props) fun j =>
      bind (Proxy.keys m j) fun keys =>
        bind (collect m j keys) (commit m i)
  | _ => Act.stop .typeError

def descriptor (m : Module) (target raw : Val) : Action Val :=
  bind (source target) fun i => bind (Act.toKey raw) fun k =>
    if (i = 0 && Act.intrinsic k) || (i = Module.arrayProto m && Act.arrayIntrinsic k) then
      .blocked "intrinsic property"
    else bind (Proxy.own m i k) reify

def gather (m : Module) (src out : Nat) : List Key → Action Val
  | [] => pure (.object out)
  | k::ks =>
    bind (Proxy.own m src k) fun
      | none => gather m src out ks
      | some d =>
        bind (reify (some d)) fun v =>
        bind (Act.defineField out k v) fun _ => gather m src out ks

def descriptors (m : Module) (target : Val) : Action Val :=
  bind (source target) fun i =>
    if i = 0 || i = Module.arrayProto m then .blocked "intrinsic descriptors"
    else .read fun s =>
      if Proxy.exotic s.heap i then
        bind (Proxy.keys m i) fun keys =>
        bind Act.allocate fun out => gather m i out keys
      else bind (Transfer.inspect m i id) fun src =>
        .read fun t =>
          let (id,h) := Objects.OwnDescriptors.run 0 bag t.heap src
          .write {t with heap := h} (pure (.object id))

end Defs
end JsProof.Flow
