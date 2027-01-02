import Test262IntlGetter
import FlowIntrinsicPublish
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Binding the descriptor to a var publishes it on the Script global.
A const has an uninitialized period and rejects every later assignment.
The two-value checks refer to separate names in the local scope.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.GetterMetadata
open Test262 Test262.IntlGetter Objects
open GeneratorMeta (key str V)
open Flow (Runs)
open IntrinsicOwn (HasSlot Part Fresh Reads)
open IntrinsicPlans (equal system Trace)
open IntrinsicType (Callability typeOf)
variable {S : Type} {h t u : Heap S} {global : Object} {calls : Callability}
  {gl i j g proto : ObjectId} {strict : Bool} {src : String}
  {p : IntlGetter.Program} {k : Key} {v : V}

open Flow.Linear (fetch fetching require require_iff)

def initLocal (strict : Bool) (k : Key) (v : V) : Flow.Linear.Code TopLevel.Env Unit :=
  .read fun ctx =>
    fetch (ctx.declare (.script strict) k .constant) fun before =>
    .write before <| .read fun pending =>
    require (pending.read (.script strict) k = none) <|
    fetch (pending.initialize k v) fun after =>
    .write after <| .read fun initialized =>
    require (initialized.read (.script strict) k = some v) (.done ())

def Fixed (strict : Bool) (global : Object) (k : Key) (v : V) :=
  ∃ t, Runs Flow.Linear.machine (initLocal strict k v) ⟨global,[]⟩ () t ∧
    t.target = global ∧ ∀ other, t.assign (.script strict) k other = none

theorem fixed : Fixed strict global k v ↔ Constant strict global k v := by
  constructor
  · rintro ⟨_,run,root,immutable⟩
    rw [initLocal,Runs.read_iff,fetching] at run
    obtain ⟨_,entered,rest⟩ := run
    rw [Runs.write_iff,Runs.read_iff,require_iff] at rest
    obtain ⟨tdz,more⟩ := rest
    obtain ⟨_,done,tail⟩ := fetching.mp more
    rw [Runs.write_iff,Runs.read_iff,require_iff,Runs.done_iff] at tail
    obtain ⟨read,_,rfl⟩ := tail
    exact ⟨_,_,entered,tdz,done,read,root,immutable⟩
  · rintro ⟨_,t,entered,tdz,done,read,root,immutable⟩
    exact ⟨t,.read (fetching.mpr ⟨_,entered,.write (.read (require_iff.mpr
      ⟨tdz,fetching.mpr ⟨_,done,.write (.read (require_iff.mpr ⟨read,.done⟩))⟩⟩))⟩),root,immutable⟩

def publish (gl j : ObjectId) : IntrinsicPlans.Code S Unit :=
  IntrinsicPlans.seq (IntrinsicPlans.put gl (key "desc") (.object j))
    (equal gl (key "desc") (.object j))

def Bound (strict : Bool) (global : Object) (t u : Heap S) (gl j g : ObjectId) :
    IntlGetter.Form → Prop
  | .variable => Trace (publish gl j) t () u
  | .getter => t = u ∧ Fixed strict global (key "getter") (.object g)
  | .ifGetter => t = u ∧ Fixed strict global (key "propdesc") (.object j) ∧
      Fixed strict global (key "getter") (.object g)
  | .descriptor | .ifDescriptor => t = u ∧ Fixed strict global (key "propdesc") (.object j)

theorem bound {form : IntlGetter.Form}
    (live : form = .variable → HasSlot t gl (key "desc") (IntrinsicOwn.slot .undef)) :
    Bound strict global t u gl j g form ↔ IntlGetter.Bind strict global t u gl j g form := by
  cases form with
  | «variable» =>
    rw [Bound,IntlGetter.Bind,IntrinsicPlans.trace_iff,publish,IntrinsicPlans.seq_iff]
    constructor
    · rintro ⟨_,written,checked⟩
      obtain ⟨ok,rfl⟩ := IntrinsicPlans.equal_iff.mp checked
      exact ⟨(IntrinsicPlans.put_iff (live rfl)).mp written,ok⟩
    · rintro ⟨written,read⟩
      exact ⟨_,(IntrinsicPlans.put_iff (live rfl)).mpr written,IntrinsicPlans.equal_iff.mpr ⟨read,rfl⟩⟩
  | ifGetter => exact and_congr Iff.rfl (and_congr fixed fixed)
  | _ => exact and_congr Iff.rfl fixed

end JsProof.JSCert.Registered.GetterMetadata
