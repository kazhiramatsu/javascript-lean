import Test262ArrayIntrinsicRealm
import ObjectArrayCreate

/-!
The revocable proxy uses ObjectTag's live link, trap lookup, revoker
and callback tables. The source arrow forwards every key by Reflect.get.
Its lexical switch may revoke before forwarding. The observed receiver is
always the original proxy and the target snapshot survives revocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration

def create (h : World) : Option (Nat × World) := do
  let t ← ObjectTag.write h "revokeOnGet" (flag false) true
  let a ← Arrays.literal (some arrayProto) []
  let (.object target,t) := allocate t a (.native .array) | none
  let t ← ObjectTag.write t "proxyTarget" (.object target) true
  let (.object handle,u) := ObjectTag.newProxy t target true (some "revoke") | none
  let u ← ObjectTag.write u "proxyObj" (.object handle)
  let .object proxy ← Indexed.read u handle (key "proxy") | none
  let u ← ObjectTag.write u "proxy" (.object proxy)
  let .object fn ← Indexed.read u handle (key "revoke") | none
  let u ← ObjectTag.write u "revoke" (.object fn)
  let .live _ handler := link u proxy | none
  let .object trap ← Indexed.read u handler (key "get") | none
  return (target,u.setNode trap (ObjectBox.functionObject 3))

def setup (h : World) : Option World := do
  let (i,t) ← create h
  let (.normal true,u) ← Objects.set call t i joinKey .undef (.object i) t.nodes.length | none
  return u

def Setup (h u : World) : Prop := ∃ i t,
    create h = some (i,t) ∧
    Set call t i joinKey .undef (.object i) t.nodes.length (.normal true,u)

theorem prepared {h u} (ok : setup h = some u) : Setup h u := by
  obtain ⟨⟨i,t⟩,created,ok⟩ := unpack ok
  obtain ⟨⟨status,v⟩,write,e⟩ := unpack ok
  cases status with
  | normal b => cases b <;> cases e;exact ⟨i,t,created,set_iff.mpr write⟩
  | _ => cases e

def revoke (h : World) (i : Nat) : Option World := do
  let .object fn ← ObjectTag.lookup h "revoke" | none
  let some (.revoke target) := callback h fn | none
  guard (decide (i = target))
  return ObjectTag.revoke (record h (.callback fn .undef [])) i

def enter (h : World) (fn handler target : Nat) (k : Key) (r : V) : Option World := do
  let .object id := r | none
  let some (.selfRevoke "revoke") := callback h fn | none
  guard (decide (ObjectTag.lookup h "proxyTarget" = some (.object target) ∧ ObjectTag.lookup h "proxy" = some r))
  let t := record h (.callback fn (.object handler) [.object target,ObjectTag.keyValue k,r])
  let .primitive (.flag b) ← ObjectTag.lookup t "revokeOnGet" | none
  if b then revoke t id else some t

def forward (h : World) (fn handler target : Nat) (k : Key) (r : V) : ObjectTag.ResultOf := do
  let t ← enter h fn handler target k r
  Objects.get call t target k r t.nodes.length

theorem forwarded {h fn handler target k r out}
    (ok : forward h fn handler target k r = some out) :
    ∃ t, enter h fn handler target k r = some t ∧ Get call t target k r t.nodes.length out := by
  obtain ⟨t,ran,got⟩ := unpack ok
  exact ⟨t,ran,get_iff.mpr got⟩

def hooks : Proxies.Hooks ObjectTag.State :=
  { ObjectTag.hooks with
    read := fun h f owner target k r => (forward h f owner target k r).getD (ObjectTag.invalid h) }

def tagger : Tagging.Operations ObjectTag.State :=
  { ObjectTag.ops with get := Proxies.get hooks call }

def read (h : World) (i : Nat) (k : Key) := tagger.get h i k (.object i)

theorem trap_result {h i target handler f k v u o}
    (proxy : link h i = .live target handler) (base : link h target = .ordinary)
    (trap : ObjectTag.trap h handler .read = (.normal (some f),h))
    (returned : forward h f handler target k (.object i) = some (.normal v,u))
    (seen : u.node target = some o) :
    read h i k = Proxies.checked (Proxies.honorsRead v (o.own k)) u v := by
  have called : hooks.read h f handler target k (.object i) = (.normal v,u) := by
    change (forward h f handler target k (.object i)).getD _ = _
    rw [returned];rfl
  exact Proxies.read_normal proxy base trap called seen call
end JsProof.Test262.ArrayIntrinsic
