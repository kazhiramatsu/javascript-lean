import JModelArrayOfPrefix
import FlowArrayFromArray
import Test262ArrayOf

/-!
The constructor branch reads the function prototype before allocating
a receiver. A user body can replace that receiver with a proxy, return
normally, or throw. The intrinsic Array branch and the ArrayCreate
fallback both use the ordinary array creation plan.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects Test262
open ArrayOf (State Memory Builder)
open Iteration
open Flow.Linear (Code fetch insist effect lookup_eq)
open IteratorBuild.Id (arrayCtor arrayProto)
open GeneratorMeta (key)
open Assign (indexKey lengthKey)

abbrev Build := Code Memory (Objects.Completion ObjectId)

def field (i : ObjectId) (k : Key) (d : Objects.Properties.Fields) : Build :=
  .read fun h => fetch (h.node i) fun o =>
    fetch (Objects.Properties.define o k d) fun updated =>
      .write (h.setNode i updated) (.done (.normal i))

theorem field_effect (i k d h) : effect (field i k d) h = ArrayOf.bindField h i k d := by
  rw [field,effect,ArrayOf.bindField]
  exact lookup_eq (fun _ => lookup_eq fun _ => rfl)

def replacement : Build :=
  .read fun h =>
    let (target,t) := h.allocate IteratorBuild.plain
    .write t <| .read fun u =>
      let (handler,w) := u.allocate (IteratorBuild.plain.put (key "defineProperty")
        (.fresh (.object ArrayOf.trapId)))
      .write w <| .read fun z =>
        let (proxy,last) := z.allocate {}
        .write {last with extra := {last.extra with proxy := some ⟨proxy,target,handler⟩}}
          (.done (.normal proxy))

def body (b : Builder) (i : ObjectId) (n : V) : Build :=
  match b with
  | .user => .done (.normal i)
  | .count => .read fun h => fetch (ArrayOf.note h (.object i) n) fun next =>
      .write next (.done (.normal i))
  | .replace seed => field i (indexKey 0) (.full (IteratorBuild.readonly seed))
  | .record => field i lengthKey (ArrayOf.accessor ArrayOf.recordId)
  | .throwLength => field i lengthKey (ArrayOf.accessor ArrayOf.lengthId)
  | .throwStart => .read fun h =>
      let (status,t) := ArrayOf.thrown (α := ObjectId) .construct h
      .write t (.done status)
  | .throwIndex => replacement
  | .fixed => field i (indexKey 0) ArrayOf.fixed
  | .sealed => .read fun h => fetch (h.node i) fun o =>
      .write (h.setNode i (Integrity.close o)) (.done (.normal i))
  | _ => .blocked "unsupported constructor"

theorem body_effect (b i n h) : effect (body b i n) h = ArrayOf.body b h i n := by
  cases b with
  | count => rw [body,effect,ArrayOf.body]; exact lookup_eq fun _ => rfl
  | record | throwLength | replace | fixed => exact field_effect _ _ _ _
  | sealed =>
    rw [body,effect,ArrayOf.body,Integrity.ordinary]
    dsimp only
    cases h.node i <;> rfl
  | _ => rfl

def user (b : Builder) (c n : V) : Build :=
  match c with
  | .object fn => .read fun h =>
    fetch (Indexed.read h fn (key "prototype")) fun proto =>
      insist (decide (proto = .object b.proto)) <|
        let (i,t) := h.allocate {prototype := some b.proto}
        .write t (body b i n)
  | _ => .blocked "constructor is not an object"

theorem user_effect (b c n h) : effect (user b c n) h = ArrayOf.user b h c n := by
  cases c with
  | object fn =>
    rw [user,effect,ArrayOf.user]
    apply lookup_eq
    intro proto
    rw [Flow.Linear.test]
    apply Flow.Linear.continue_eq
    intro _
    exact body_effect ..
  | _ => rfl

def construct (b : Builder) (c : V) (args : List V) : Build :=
  insist (decide (c = b.ctor)) <|
    match args with
    | [.primitive (.number x)] =>
      fetch (Arrays.asLength x) fun n =>
        insist (decide (Iteration.ArrayFrom.index n = .primitive (.number x))) <|
          if c = .object arrayCtor then Flow.FromPlan.arrayTarget arrayProto (some n)
          else user b c (.primitive (.number x))
    | _ => .blocked "expected one numeric length"

theorem construct_effect (b c args h) :
    effect (construct b c args) h = ArrayOf.construct b h c args := by
  unfold construct ArrayOf.construct
  rw [Flow.Linear.test]
  apply Flow.Linear.continue_eq
  intro _
  cases args with
  | nil => rfl
  | cons head tail =>
    cases head with
    | primitive d =>
      cases d with
      | number x =>
        cases tail with
        | cons => rfl
        | nil =>
          apply lookup_eq
          intro n
          rw [Flow.Linear.test]
          apply Flow.Linear.continue_eq
          intro _
          by_cases hit : c = .object arrayCtor
          · rw [ite_eq_left hit,ite_eq_left hit,Flow.FromPlan.array_target]
          · rw [ite_eq_right hit,ite_eq_right hit,user_effect]
      | _ => rfl
    | _ => rfl

end JsProof.JSCert.Registered.ArrayOfVM
