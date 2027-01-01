import FlowAsyncPromiseResolveHooks

/-!
Immediate calls precede publication of the new promise. Deferred calls
follow registration of observers and an optional earlier invocation.
Both paths retain a failed synchronous assertion and its exact store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseResolveComposition
open AsyncPromiseResolve
open PromiseMethod (World Job Pair Call)
open PromiseMethodComposition (Small)
open PromiseNative (returned changed)
open Flow.Linear (Code effect expansion store fetch insist)


abbrev Phase := Receipt ⊕ Context

def view : Launch → Phase × World
  | .ready q => (.inr q.info,q.world)
  | .assertion r w => (.inl r,w)

def immediate (hooks : Hooks) (name : String) (o : Watch)
    (expected : Values.Datum) (call : Request) (replaceLater : Bool) : Small Phase :=
  PromiseNative.grant.bind fun cap =>
    (write cap call).bind fun r =>
      (PromiseMethodComposition.update fun w => w.put name (.value (.promise cap.dest))).bind
        fun _ => (assertWrite expected).bind fun ok =>
          if !ok then .done (.inl r) else
            (update hooks replaceLater).bind fun h =>
              (watch cap.dest o).bind fun info => .done (.inr ⟨cap,info,h,some r⟩)

theorem immediate_eq (hooks : Hooks) (name : String) (o : Watch)
    (expected : Values.Datum) (call : Request) (b : Bool) (s : World) :
    effect (immediate hooks name o expected call b) s =
      (immediateEntry s hooks name o expected call b).map view := by
  rw [immediate,Flow.Linear.sequence,PromiseNative.grant_eq,immediateEntry]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,write_eq]
  cases assign s.allocate s.fresh call with
  | none => rfl
  | some r =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,changed (PromiseMethodComposition.Changes.update ..)]
    cases r.written.put name (.value (.promise s.fresh.dest)) with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,assertWrite_eq]
      cases assertion t expected with
      | none => rfl
      | some a =>
        obtain ⟨ok,u⟩ := a
        cases ok with
        | false => rfl
        | true =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [ite_eq_right (by decide),ite_eq_right (by decide),Flow.Linear.sequence,update_eq]
          cases replace u hooks b with
          | none => rfl
          | some pair =>
            obtain ⟨h,v⟩ := pair
            dsimp only [Option.bind_eq_bind,Option.bind]
            rw [Flow.Linear.sequence,watch_eq]
            cases register v s.fresh.dest o <;> rfl

def patch : Option (List Call) → Small Unit
  | none => .done ()
  | some body => PromiseMethodComposition.statement (.overrideThen "thenable" body)

def earlier : Option (String × PromiseMethod.Expr) → Small Unit
  | none => .done ()
  | some pair => PromiseMethodComposition.statement (.invoke pair.1 pair.2)

theorem patch_eq (x : Option (List Call)) (s : World) : store (patch x) s = override s x := by
  cases x with
  | none => rfl
  | some xs => exact changed (PromiseMethodComposition.statement_exact s (.overrideThen "thenable" xs))

theorem earlier_eq (x : Option (String × PromiseMethod.Expr)) (s : World) :
    store (earlier x) s = priorCall s x := by
  cases x with
  | none => rfl
  | some a => exact changed (PromiseMethodComposition.statement_exact s (.invoke a.1 a.2))

def deferred (hooks : Hooks) (name : String) (o : Watch) (expected : Values.Datum)
    (save : List Call) (custom : Option (List Call))
    (prior : Option (String × PromiseMethod.Expr)) (saved : String)
    (x : PromiseMethod.Expr) : Small Phase :=
  .read fun s =>
    (PromiseMethodComposition.statement (.chain (.construct save) [] (some name))).bind fun _ =>
      (patch custom).bind fun _ => (watch s.fresh.dest o).bind fun info =>
        (earlier prior).bind fun _ => .read fun w =>
          fetch (external w saved s.fresh x) fun call =>
            (write s.fresh call).bind fun r =>
              (assertWrite expected).bind fun ok =>
                if !ok then .done (.inl r) else .done (.inr ⟨s.fresh,info,hooks,some r⟩)

theorem deferred_eq (h : Hooks) (name : String) (o : Watch) (expected : Values.Datum)
    (save : List Call) (custom : Option (List Call))
    (prior : Option (String × PromiseMethod.Expr)) (saved : String)
    (x : PromiseMethod.Expr) (s : World) :
    effect (deferred h name o expected save custom prior saved x) s =
      (deferredEntry s h name o expected save custom prior saved x).map view := by
  rw [deferred,effect,Flow.Linear.resume,changed (PromiseMethodComposition.statement_exact ..),
    deferredEntry]
  cases PromiseMethod.execute s (.chain (.construct save) [] (some name)) with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,patch_eq]
    cases override t custom with
    | none => rfl
    | some u =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,watch_eq]
      cases register u s.fresh.dest o with
      | none => rfl
      | some a =>
        obtain ⟨i,v⟩ := a
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.resume,earlier_eq]
        cases priorCall v prior with
        | none => rfl
        | some w =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [effect,Flow.Linear.lookup]
          cases external w saved s.fresh x with
          | none => rfl
          | some req =>
            dsimp only [Option.bind_eq_bind,Option.bind]
            rw [Flow.Linear.sequence,write_eq]
            cases assign w s.fresh req with
            | none => rfl
            | some r =>
              dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
              rw [Flow.Linear.sequence,assertWrite_eq]
              cases assertion r.written expected with
              | none => rfl
              | some a => obtain ⟨ok,_⟩ := a; cases ok <;> rfl

end JsProof.Test262.AsyncPromiseResolveComposition
