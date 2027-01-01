import FlowClassTrapFrameExit

/-! Validate the answer against the target as it is after the handler
    returns. A successful assignment evaluates to its right-hand side. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def claim (ok : Bool) (v : V) : Code V := insist ok (.done v)

theorem claim_effect (ok v s) :
    effect (claim ok v) s = (do guard ok; return (v,s)) := by
  cases ok <;> rfl

def normal (op : Operation) (a : V) : Code V :=
  .read fun s => fetch (s.ordinary s.target) fun o =>
  let yes := Properties.truthy a
  match op with
  | .read k _ => claim (Proxies.honorsRead a (o.own k)) a
  | .write k v _ => claim (yes && Proxies.honorsWrite v (o.own k)) v
  | .has k => claim (yes || Proxies.honorsOwn o k none) (flag yes)
  | .remove k => claim (yes && Proxies.honorsOwn o k none) (flag true)
  | .define k d => claim (yes && Integrity.Proxy.honorsDefine o k d) (.object s.proxy)
  | .proto => fetch (match a with
      | .object i => some (some i)
      | .primitive .null => some none
      | _ => none) fun base => claim (o.extensible || o.prototype == base) a
  | .reparent i =>
    claim (yes && (o.extensible || o.prototype == some i)) (.object s.proxy)
  | .extensible => claim (o.extensible == yes) (flag yes)
  | .prevent => claim (yes && !o.extensible) (.object s.proxy)
  | _ => .blocked "unexpected ordinary result"

theorem normal_effect (op a s) : effect (normal op a) s = ordinaryReply s op a := by
  rw [normal.eq_def,effect,ordinaryReply]
  apply Reads.visit
  intro o
  cases op with
  | proto =>
    cases a with
    | symbol => rfl
    | object i => exact claim_effect (o.extensible || o.prototype == some i) (.object i) s
    | primitive d =>
      cases d <;> first | rfl | exact claim_effect (o.extensible || o.prototype == none) (.primitive .null) s
  | own | keys | apply | construct => rfl
  | _ => exact claim_effect ..

def descriptor (k : Key) (d : Option Descriptor) : Code V :=
  .read fun s => fetch (s.ordinary s.target) fun o =>
  insist (Proxies.honorsOwn o k d) <|
  match d with
  | none => .done .undef
  | some desc =>
    let attrs := Properties.Fields.full desc
    insist (!attrs.accessor) <|
      (fresh (descriptorObject attrs)).bind fun id => .done (.object id)

theorem descriptor_effect (k d s) :
    effect (descriptor k d) s = finish s (.own k) (.descriptor d) := by
  rw [descriptor.eq_def,effect,finish.eq_def]
  apply Reads.visit
  intro o
  cases Proxies.honorsOwn o k d with
  | false => rfl
  | true =>
    cases d with
    | none => rfl
    | some desc =>
      let attrs := Properties.Fields.full desc
      change effect (insist (!attrs.accessor)
        ((fresh (descriptorObject attrs)).bind fun i => .done (Objects.Value.object i))) s =
          (do
           guard (!attrs.accessor)
           let (id,t) := s.fresh (descriptorObject attrs)
           return (Objects.Value.object id,t))
      cases attrs.accessor <;> rfl

def listed (which : Keys) (ks : List Key) : Code V :=
  .read fun s => fetch (s.ordinary s.target) fun o =>
  insist (Proxies.honorsKeys o ks) <|
  let vs := (which.collect o ks).map fromKey
  (array vs.length vs).bind fun id => .done (.object id)

theorem listed_effect (which ks s) :
    effect (listed which ks) s = finish s (.keys which) (.keys ks) := by
  rw [listed,effect,finish]
  apply Reads.visit
  intro o
  cases Proxies.honorsKeys o ks <;> rfl

def validate : Operation → Reply → Code V
  | .apply ..,.value result => .done result
  | .construct ..,.value (.object i) => .done (.object i)
  | .own k,.descriptor d => descriptor k d
  | .keys which,.keys ks => listed which ks
  | op,.value a => normal op a
  | _,_ => .blocked "unexpected trap result"

theorem validate_effect (op reply s) : effect (validate op reply) s = finish s op reply := by
  cases reply with
  | descriptor => cases op <;> first | rfl | exact descriptor_effect ..
  | keys => cases op <;> first | rfl | exact listed_effect ..
  | value a =>
    cases op with
    | apply => rfl
    | construct => cases a <;> first | rfl | (dsimp only [validate,finish]; rw [normal_effect])
    | _ => (dsimp only [validate,finish]; rw [normal_effect])

theorem assigned {s : StoreState} {k v i result z t}
    (ran : Flow.Runs machine (validate (.write k v i) (.value result)) s z t) :
    z = v ∧ t = s ∧ Properties.truthy result = true ∧
      ∃ obj, s.ordinary s.target = some obj ∧ Proxies.honorsWrite v (obj.own k) = true := by
  rw [Flow.Linear.runs_iff,validate_effect] at ran
  exact assignment_requires ran

end JsProof.Test262.ProxyCall.TrapFlow
