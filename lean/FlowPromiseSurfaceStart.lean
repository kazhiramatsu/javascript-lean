import FlowPromiseSurfaceLookup
import FlowPromiseNative

/-! Allocation creates distinct function objects and one shared native
capability. An optional immediate fulfillment uses the same capability
and ledger. Publishing the record allocates one more ordinary object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def function (rejected : Bool) : Code World ObjectId :=
  .read fun h =>
    let out := PromiseCallable.create h (.resolving rejected)
    .write out.2 (.done out.1)

def fresh (m : Memory) : Code World Pending :=
  .read fun h =>
    let pair := h.fresh .plain {prototype := some proto}
    .write pair.2 <|
      (function false).bind fun a => (function true).bind fun b =>
        (isolate m PromiseNative.grant).bind fun grant =>
          .read fun t => .done ⟨pair.1,⟨a,b,t⟩,grant.1,grant.2⟩

theorem fresh_eq (m : Memory) (h : World) :
    effect (fresh m) h = some (allocate h m,(allocate h m).functions.world) := by
  rw [fresh,effect,effect,sequence]
  rfl

def pending (h : World) : Query.Op Pending :=
  (isolate h (fresh {})).bind fun p => .done p.1

theorem pending_eq (h : World) : eval (pending h) = some (allocate h {}) := by
  rw [pending,Query.bind,Query.run,fresh_eq]; rfl

def ready (p : Pending) (n : Nat) : Query.Op Start :=
  (isolate p.tasks (PromiseNative.attempt p.cap (.fulfilled (PromiseMethod.number n)))).bind
    fun t => .done {p.start with memory := t.2}

theorem ready_eq (p : Pending) (n : Nat) :
    eval (ready p n) =
      (p.tasks.attempt p.cap (.fulfilled (PromiseMethod.number n)) >>= fun m =>
        some {p.start with memory := m}) := by
  rw [ready,Query.bind,Query.run,store_effect,PromiseNative.attempt_eq]
  cases p.tasks.attempt p.cap (.fulfilled (PromiseMethod.number n)) <;> rfl

def begin (h : World) : Setup → Query.Op Start
  | .bare => .done {world := h}
  | .create expected => (construct h).bind fun r =>
    insist (r.1 == expected && (r.2.role ctor).constructible) <|
      (pending r.2).bind fun p => .done p.start
  | .pending => (pending h).bind fun p => .done p.start
  | .ready n => (pending h).bind fun p => ready p n
  | .bundle => (slotValue h ctor (key "withResolvers")).bind fun
    | .object id => insist (id == factory && (h.role id).callable) <|
        (pending h).bind fun p => .read fun _ => .done p.bundle
    | _ => .blocked "resolver factory"

theorem begin_eq (h : World) (cmd : Setup) :
    eval (begin h cmd) = cmd.begin h := by
  cases cmd with
  | bare => rfl
  | pending => rw [begin,Query.bind,pending_eq]; rfl
  | ready n =>
    rw [begin,Query.bind,pending_eq]
    exact ready_eq (allocate h {}) n
  | create expected =>
    rw [begin,Query.bind,construct_eq,Setup.begin]
    cases helperTrial h with
    | none => rfl
    | some p =>
      obtain ⟨ok,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Query.test]
      cases (ok == expected && (t.role ctor).constructible) with
      | false => rfl
      | true =>
        rw [show (guard (true = true) : Option Unit) = some () by rfl]
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Query.bind,pending_eq]; rfl
  | bundle =>
    rw [begin,Query.bind,slot_eq,Setup.begin]
    cases get h ctor (key "withResolvers") with
    | none => rfl
    | some v =>
      cases v with
      | object id =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Query.test]
        cases (id == factory && (h.role id).callable) with
        | false => rfl
        | true =>
          rw [show (guard (true = true) : Option Unit) = some () by rfl]
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Query.bind,pending_eq]; rfl
      | _ => rfl

end JsProof.Test262.PromiseSurfaceComposition
