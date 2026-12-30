import Test262StackProxyFalse

/-!
The actual descriptor object logged in the trap still exists after Reflect.defineProperty and its target has the requested value. Only the getOwnPropertyDescriptor and defineProperty overrides are enabled.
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

open JsProof.Objects.Proxies.Forward.Mutations (own define write)

def compact : World := ⟨[{}, {prototype:=some 0}, {}, {}, {}, {}, {}, StackAccess.Realm.local_.prototype],[]⟩

theorem projected : compact.node 0 = base.node 0 ∧ compact.node 1 = base.node 1 ∧
    compact.node home = base.node home := ⟨rfl,rfl,rfl⟩

def single := setup compact plain .logDefine .define
def initial := spawn compact plain .logDefine .define
def consulted := record initial (.own single.owner key)
def logDefine (v : Text) :=
  record (claim consulted v) (.define single.owner key consulted.nodes.length)
def updated (v : Text) :=
  (logDefine v).setNode single.target (plain.put key (.fresh (text v)))

theorem absent : own (ops single) 2 key initial single.proxy = some (.normal none,consulted) :=
  rfl

theorem defineYes (v : Text) :
    define (ops single) 2 key (P.desc (text v)) consulted single.proxy = some (.normal true,updated v) :=
  rfl

theorem defineInvoke (v : Text) :
    invoke single initial v = some (.normal .undef,updated v) :=
  throughDefine _ (by decide) _ v absent (defineYes v)

def defineLog := [Event.own single.owner key,.define single.owner key consulted.nodes.length]

structure Created (v : Text) : Prop where
  first : own (ops single) 2 key initial single.proxy = some (.normal none,consulted)
  descriptor : fromFields (P.desc (text v)) = some (IntrinsicOwn.materialize 0 (.fresh (text v)))
  define : define (ops single) 2 key (P.desc (text v)) consulted single.proxy = some (.normal true,updated v)
  returns : invoke single initial v = some (.normal .undef,updated v)
  log : (updated v).extra = defineLog
  seen : Inspection (updated v) consulted.nodes.length (text v)
  value : Get inert (updated v) single.target key (.object single.target) 1 (.normal (text v),updated v)

theorem createdData (v : Text) : Created v :=
  ⟨absent,packed _,defineYes v,defineInvoke v,rfl,inspected rfl rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StackProxy
