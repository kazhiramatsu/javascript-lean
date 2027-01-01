import FlowProxyDefine
import ObjectProxyKeyList

/-!
Get each element in order and check its type immediately. Check for
duplicates only after the last successful read. Target enumeration and
all of its descriptor observations then run in the resulting state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Assign (lengthKey indexKey)
open Objects.ArraySearch (toLength truncate)

def readList (m : Module) (i : Nat) : Nat → Nat → Action (List Key)
  | 0,_ => Act.pure []
  | left+1,index =>
    Act.bind (Act.readAt m i (indexKey index)) fun v =>
    match Objects.Proxies.KeyList.key v with
    | none => Act.stop .typeError
    | some k => Act.bind (readList m i left (index+1)) fun rest => Act.pure (k :: rest)

def reported (m : Module) : Val → Action (List Key)
  | .object i =>
    Act.bind (Act.readAt m i lengthKey) fun v =>
    Act.bind (ArrayStore.asNumber v) fun x =>
    Act.bind (readList m i (toLength (truncate x)) 0) fun ks =>
      validated (decide ks.Nodup) ks
  | _ => Act.stop .typeError

def enumerate (m : Module) (i : Nat) : Action (List Key) :=
  if i = 0 || i = Module.arrayProto m then .blocked "intrinsic enumeration"
  else Transfer.inspect m i (·.ownKeys)

/-- Record every non-configurable key before rejecting any omission.
A nested proxy can still throw while reporting the remaining keys. -/
def required (m : Module) (i : Nat) : List Key → Action (List Key)
  | [] => Act.pure []
  | k :: ks =>
    Act.bind (own m i k) fun d =>
    Act.bind (required m i ks) fun rest =>
      if d.any (fun desc => !desc.configurable) then Act.pure (k :: rest)
      else Act.pure rest

def accepts (flexible : Bool) (ks actual fixed : List Key) : Bool :=
  fixed.all (fun k => decide (k ∈ ks)) &&
    (flexible || (actual.all (fun k => decide (k ∈ ks)) &&
      ks.all (fun k => decide (k ∈ actual))))

def keysFrom (m : Module) : Nat → Nat → Action (List Key)
  | 0,_ => .blocked "invalid proxy chain"
  | n+1,i =>
    through m i (key "ownKeys") (enumerate m) fun f handler target =>
    Act.bind (trap f handler target []) fun result =>
    Act.bind (reported m result) fun keys =>
    Act.bind (openCheck target) fun flex =>
    Act.bind (keysFrom m n target) fun actual =>
    Act.bind (required m target actual) fun fixed =>
      validated (accepts flex keys actual fixed) keys

def keys (m : Module) (i : Nat) : Action (List Key) := keysFrom m (i+1) i

def fillKeys (i : Nat) : List Key → Nat → Action Val
  | [],_ => Act.pure (.object i)
  | k :: rest,n =>
    Act.bind (ArrayStore.create i n (keyValue k)) fun _ => fillKeys i rest (n+1)

def keyArray (m : Module) (ks : List Key) : Action Val :=
  Act.bind (ArrayStore.allocate m ks.length) fun i => fillKeys i ks 0

end JsProof.Flow.Proxy
