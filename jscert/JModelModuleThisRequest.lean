import FlowDynamicArgumentLoad
import Test262DynamicThis

/-!
Follow the inherited call method before OrdinaryCallBindThis. The
conversion receives the heap *after* wrapping when the client is
sloppy. The host still receives the original text in either mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ThisRequest
open Test262 Test262.DynamicThis
open DynamicActive.Intrinsic (key)
open Flow (Runs)
open Flow.Linear (Code fetch machine effect)
open DynamicArgument (Namespace Claim)

variable {strict : Bool} {path : Values.Text} {req : DynamicThis.Request}
  {h : Realm} {m : Namespace} {c : Claim}

def boundThis (strict : Bool) (path : Values.Text) : Code Realm Objects.Value :=
  .read fun h => fetch (DynamicThis.lookup h 0 (key "call")) fun
    | (.normal fn,t) =>
      fetch (forward fn (.object 0) [.primitive (.text path)]) fun raw =>
        let (v,u) := enter strict t raw
        .write u (.done v)
    | _ => .blocked "call method lookup failed"

def request (strict : Bool) (path : Values.Text) : Code Realm DynamicThis.Request :=
  (boundThis strict path).bind fun v =>
    .read fun h => fetch (specifier h v) fun name => .done ⟨v,name,[],1⟩

theorem bound (strict : Bool) (path : Values.Text) :
    effect (boundThis strict path) realm = some (enter strict realm path) := by
  cases strict <;> rfl

theorem issued_iff : Runs machine (request strict path) realm req h ↔
    issue strict path = some req ∧ (enter strict realm path).2 = h := by
  rw [Flow.Linear.runs_iff,request,Flow.Linear.sequence,bound,issued]
  have done : effect (ThisRequest.request strict path) realm =
      some (sent strict path,(enter strict realm path).2) := by cases strict <;> rfl
  rw [ThisRequest.request,Flow.Linear.sequence,bound] at done
  rw [done]
  exact ⟨fun eq => ⟨congrArg (fun pair => some pair.1) (Option.some.inj eq),
    congrArg Prod.snd (Option.some.inj eq)⟩,
    fun ⟨a,b⟩ => congrArg some (Prod.ext (Option.some.inj a) b)⟩

theorem both (path : Values.Text) :
    Runs machine (request false path) realm (sent false path) (wrap realm path) ∧
    Runs machine (request true path) realm (sent true path) realm ∧
    (sent false path).receiver ≠ (sent true path).receiver ∧
    (sent false path).path = (sent true path).path ∧
    (wrap realm path).node 8 = some {prototype := some 5} ∧ realm.node 8 = none :=
  ⟨issued_iff.mpr ⟨issued _ _,rfl⟩,issued_iff.mpr ⟨issued _ _,rfl⟩,
    Ne.symm (distinct path),rfl,(sloppy_value path).2.1,(strict_value path).2⟩

theorem read_iff : Runs machine (DynamicArgumentComposition.read m c) m.slots () m.slots ↔
    c.agrees m = true := by
  rw [Flow.Linear.runs_iff,DynamicArgumentComposition.read_eq]
  cases c.agrees m with
  | false => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem agrees_iff : c.agrees m = true ↔
    m.read c.key = some (.value (.scalar c.expected)) := by
  refine ⟨Claim.observed,?_⟩
  intro h
  rw [Claim.agrees,h]
  exact (Harness.same_iff _ _).mpr rfl

end JsProof.JSCert.Registered.ThisRequest
