import FlowAsyncYieldStarAcquire

/-! Submitting a request synchronously enters the generator, retaining
    the active request while the awaited operation is outstanding.
    An adapted record extracts done and value before its first await.
    A direct async request gets then and may post an assimilation job. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)

open AsyncYieldStar (awaited forwarded key Method)

abbrev Commands := List AsyncYieldStar.Op

def awaitInner (p : AsyncYieldStar.Program) (fresh req id : Nat) : Code (Commands) :=
  data fun d =>
    if d.binding.asyncMode then
      (get p.setup id (key "then")).bind fun
      | .primitive .undef =>
        .done [.alloc,.settle fresh (.fulfilled (.object id)),.on fresh (.inner req none)]
      | .object fn => data fun t =>
        let index := if t.heap.extra.count == 1 then 0 else 2
        .done [.alloc,.post fresh id fn index,.on fresh (.inner req none)]
      | _ => .blocked "unexpected then value"
    else
      (inspect p.setup id).bind fun reply =>
        let ops := awaited (fresh+1) (.text reply.value) (.wrap fresh req reply.value)
        .done (.alloc :: ops ++ [AsyncYieldStar.Op.on fresh (.inner req (some reply))])

def delegate (p : AsyncYieldStar.Program) (fresh req : Nat)
    (method : Method) (v : Values.Datum) : Code (Commands) :=
  data fun d => (invoke p.setup d.binding method v).bind (awaitInner p fresh req)

def begin (p : AsyncYieldStar.Program) (req : Nat) (r : Request) : Code (Commands) :=
  data fun d =>
    let v := forwarded d.requests.isEmpty r
    if r.method == .leave then .done (awaited (req+1) v (.resumeReturn req))
    else delegate p (req+1) req r.method v

def submit (p : AsyncYieldStar.Program) (fresh : Nat) (r : Round)
    (rest : List Round) : Code (Commands) :=
  data fun d =>
    demand (d.phase = .suspended ∧ d.active.isNone) <|
      store {d with phase := .executing,active := some ⟨fresh,r,rest,none⟩} <|
        (begin p fresh r.request).bind fun ops =>
          data fun t =>
            let child := Op.fresh ops (fresh+1)
            let callbacks := [Op.alloc,.on fresh (.observer fresh child),
              .alloc,.on child (.finish (child+1) rest.isEmpty)]
            store {t with requests := d.requests ++ [r.request]} <|
              .done (.alloc :: ops ++ callbacks)

variable {m : System} {d : Data} {p : AsyncYieldStar.Program}

theorem awaitInner_exact (fresh req id : Nat) :
    Yields m (awaitInner p fresh req id) d (AsyncYieldStar.awaitInner p d fresh req id) := by
  apply Yields.data
  unfold AsyncYieldStar.awaitInner
  cases d.binding.asyncMode with
  | false =>
    rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    apply Touches.continueWith (inspect_exact _ _)
    exact fun _ _ => Yields.done
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    apply Touches.continueWith (get_exact _ _ _)
    intro v h
    cases v with
    | object => dsimp only; apply Yields.data; exact Yields.done
    | primitive x => cases x <;> first | exact Yields.done | exact Yields.fail
    | _ => exact Yields.fail

theorem delegate_exact (fresh req : Nat) (method : Method) (v : Values.Datum) :
    Yields m (delegate p fresh req method v) d
      (AsyncYieldStar.delegate p d fresh req method v) := by
  apply Yields.data
  unfold AsyncYieldStar.delegate
  apply Touches.continueWith (invoke_exact _ _ _ _)
  exact fun _ _ => awaitInner_exact _ _ _

theorem begin_exact (req : Nat) (r : Request) :
    Yields m (begin p req r) d (AsyncYieldStar.begin p d req r) := by
  apply Yields.data
  dsimp only [AsyncYieldStar.begin]
  cases (r.method == .leave)
  · exact delegate_exact _ _ _ _
  · exact Yields.done

theorem submit_exact (fresh : Nat) (r : Round) (rest : List Round) :
    Yields m (submit p fresh r rest) d (AsyncYieldStar.submit p d fresh r rest) := by
  apply Yields.data
  dsimp only [AsyncYieldStar.submit]
  apply Yields.demand
  intro ready
  apply Yields.store
  apply Yields.bind (begin_exact _ _)
  exact fun _ _ => Yields.data (Yields.store Yields.done)

theorem busy {fresh : Nat} {r : Round} {rest : List Round} {q : Tasks} {ops : Commands}
    {t : World} (busy : d.phase ≠ .suspended ∨ d.active.isNone = false) :
    ¬ Runs m (submit p fresh r rest) ⟨d,q⟩ ops t := by
  intro run
  have complete := ((submit_exact _ _ _).mp run).1
  unfold AsyncYieldStar.submit at complete
  obtain ⟨_,ok,_⟩ := AsyncEdge.bind_some complete
  obtain ⟨phase,empty⟩ := AsyncEdge.guard_true ok
  cases busy with
  | inl bad => exact bad phase
  | inr bad => cases bad.symm.trans empty

end JsProof.Test262.AsyncYieldStarComposition
