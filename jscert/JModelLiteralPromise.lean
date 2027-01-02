import JModelLiteralNames

/-!
For the empty asynchronous method the internal state settles before
the returned object is observed. No subscriber is installed. The
prototype-chain observation uses this same object's final store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open Objects (ObjectId)

def fulfill : Task ObjectId :=
  .read fun h =>
    let q := h.extra.promises
    let (i,t) := h.allocate {prototype := some promiseProto}
    .write {t with extra := {t.extra with promises := q.alloc}} <|
      .read fun active =>
        fetch (active.extra.promises.settle q.fresh (.fulfilled (.scalar .undef))) fun ledger =>
          let extra := {active.extra with
            promises := ledger
            results := (i,q.fresh)::active.extra.results}
          .write {active with extra} (.done i)

theorem fulfill_eq (h : Store) : effect fulfill h = promiseResult h := by
  rw [fulfill,effect,effect,effect,Flow.Linear.lookup,promiseResult]
  dsimp only
  cases h.extra.promises.alloc.settle h.extra.promises.fresh (.fulfilled (.scalar .undef)) <;> rfl

theorem ledger {i : ObjectId} {h t : Store} (run : Ends fulfill h i t) :
    h.node i = none ∧ t.node i = some {prototype := some promiseProto} ∧
    t.extra.results = (i,h.extra.promises.fresh)::h.extra.results ∧
    t.extra.promises.lookup h.extra.promises.fresh = some (.settled (.fulfilled (.scalar .undef))) ∧
    t.extra.promises.queue = h.extra.promises.queue ∧
    t.extra.promises.unhandled = h.extra.promises.unhandled := by
  obtain ⟨_,_,known,post⟩ := settled h
  rw [relation,runs_iff,fulfill_eq] at run
  cases Option.some.inj (known.symm.trans run)
  exact post

def asyncCall (id home : ObjectId) : Task ObjectId :=
  (frame id (.explicit home) []).bind fun f =>
    match f.code.kind, f.code.body with
    | .asyncMethod,.empty =>
      .read fun t => .write (LiteralMethod.record t .body) fulfill
    | _,_ => .blocked "expected empty async method"

theorem async_eq (id home : ObjectId) (h : Store) :
    effect (asyncCall id home) h = asyncEmpty h id home := by
  rw [asyncCall,sequence,frame_eq,asyncEmpty]
  cases LiteralMethod.enter h id (.explicit home) [] with
  | none => rfl
  | some pair =>
    obtain ⟨f,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases f.code.kind with
    | asyncMethod =>
      cases f.code.body with
      | empty => exact fulfill_eq _
      | _ => rfl
    | _ => rfl

def walk (id : ObjectId) : Task Bool :=
  .read fun h => fetch (h.node id) fun o =>
    fetch (Objects.Prototypes.walk h promiseProto o.prototype h.nodes.length) .done

theorem instance_eq (h : Store) (id : ObjectId) :
    effect (walk id) h = (tested h id).map (·,h) := by
  rw [walk,effect,Flow.Linear.lookup,tested]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases Objects.Prototypes.walk h promiseProto o.prototype h.nodes.length <;> rfl

def promise (strict : Bool) : Task Report :=
  fresh.bind fun home =>
  (install home .asyncMethod "method" strict 0 .empty).bind fun f =>
  (saveAs "obj" (.object home)).bind fun _ =>
  (asyncCall f home).bind fun p =>
  (saveAs "p" (.object p)).bind fun _ =>
  (walk p).bind fun yes => record [.truth yes]

theorem promise_eq (strict : Bool) :
    effect (promise strict) initial = (LiteralMethod.promise strict).map packed := by
  rw [promise,sequence,fresh,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,
    install_eq,LiteralMethod.promise]
  generalize initial.allocate LiteralMethod.fresh = pair
  obtain ⟨home,h⟩ := pair
  dsimp only
  cases once h home .asyncMethod "method" strict 0 .empty with
  | none => rfl
  | some pair =>
    obtain ⟨f,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,async_eq]
    cases asyncEmpty (save t "obj" (.object home)) f home with
    | none => rfl
    | some pair =>
      obtain ⟨p,u⟩ := pair
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence,saveAs,emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,instance_eq]
      cases tested (save u "p" (.object p)) p <;> rfl

end JsProof.JSCert.Registered.LiteralPlan
