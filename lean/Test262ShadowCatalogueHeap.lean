import Test262ShadowCall
import ObjectProxyMutationWrite

/-!
The proxy forwards x and used writes to the original target. Its own
apply trap receives the selected handler, target and fresh argument array.
The projection records each successful write and its actual heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCatalogue
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open Objects Proxies Forward
open ProxyForward (innerId targetId handlerId trapId arrayProto contextId otherId resultId)
open GlobalVisibility (varKey)
abbrev Store := Heap Unit

def path : Proxies.Method → Lookup Unit
  | .own => ProxyForward.lookup "getOwnPropertyDescriptor"
  | .define => ProxyForward.lookup "defineProperty"
  | .write => ProxyForward.lookup "set"
  | _ => fun _ _ => none

def api : Mutations.API Unit :=
  ⟨ProxyForward.links,path,ProxyForward.lookup "deleteProperty",ProxyForward.inert,
    fun _ _ _ _ => none,fun _ _ _ _ _ => none,fun _ _ _ _ _ _ => none,
    fun h i k d => Integrity.ordinary.define h i k d⟩

def blank : Store :=
  ProxyForward.initial () (ShadowBase.fn "fn" 0) (.trap "apply") .absent
    (ShadowBase.fn "arrow" 1) (ShadowBase.fn "aFn" 0) (ShadowBase.fn "genFn" 0)

def x := varKey "x"
def used := varKey "used"
def value := ShadowBase.str "secrets"

def set (i : Nat) (k : Key) (v : Objects.Value) (h : Store) :=
  Mutations.write api 2 2 i k v h i

def installed (h : Store) (i : Nat) :=
  match set i x value h with
  | some (.normal true,t) => t
  | _ => h

def staged : Store := installed (installed blank targetId) contextId
def populated := installed (installed (installed staged innerId) otherId) resultId

def bindings : List Nat := [targetId,contextId,innerId,otherId,resultId]

def Built :=
  let f := installed blank targetId
  let p := installed staged innerId
  let a := installed p otherId
  Mutations.Written api 2 2 targetId x value blank targetId (.normal true,f) ∧
    Mutations.Written api 2 2 contextId x value f contextId (.normal true,staged) ∧
    Mutations.Written api 2 2 innerId x value staged innerId (.normal true,p) ∧
    Mutations.Written api 2 2 otherId x value p otherId (.normal true,a) ∧
    Mutations.Written api 2 2 resultId x value a resultId (.normal true,populated) ∧
    bindings.map (fun i => ProxyForward.getThrough populated i x) = List.replicate 5 (some value)

theorem built : Built :=
  ⟨Mutations.write_iff.mp rfl,Mutations.write_iff.mp rfl,Mutations.write_iff.mp rfl,
    Mutations.write_iff.mp rfl,Mutations.write_iff.mp rfl,rfl⟩

def trap : BoundForward.Call Unit := fun h i self args => do
  guard (i = trapId ∧ self = .object handlerId)
  let [.object target,.primitive .undef,.object arr] := args | none
  guard (target = targetId ∧
    ProxyForward.getThrough h arr Objects.Assign.lengthKey = some (ShadowBase.num 0))
  let (.normal true,t) ← set innerId used (ShadowBase.num 1) h | none
  return (.normal (ShadowBase.num 39),t)

def machine := ProxyForward.invokes (fun _ _ _ _ => none) (fun _ _ _ _ => none) trap
def array := listSite populated arrayProto []
def after : Store :=
  match set innerId used (ShadowBase.num 1) array.2 with
  | some (.normal true,t) => t
  | _ => array.2

def Changed :=
  ProxyForward.getThrough populated innerId used = some .undef ∧
  Arguments populated arrayProto [] array.1 array.2 ∧
  Forward.call machine 1 populated innerId .undef [] = some (.normal (ShadowBase.num 39),after) ∧
  Mutations.Written api 2 2 innerId used (ShadowBase.num 1) array.2 innerId (.normal true,after) ∧
  ProxyForward.getThrough after innerId used = some (ShadowBase.num 1) ∧
  ProxyForward.getThrough after targetId used = some (ShadowBase.num 1)

theorem changed : Changed := by
  have pick := Forward.selected_apply (m:=machine) (h:=populated) (t:=populated)
    (target:=targetId) (i:=innerId) (owner:=handlerId) (f:=trapId) (self:=.undef)
    (fuel:=0) (args:=[]) rfl rfl (by decide)
  exact ⟨rfl,pick.1,pick.2.trans rfl,Mutations.write_iff.mp rfl,rfl,rfl⟩

end JsProof.Test262.ShadowCatalogue
