import ObjectPrototypeChange

/-! §§20.1.2.23, 28.1.13 and the normative optional 20.1.3.8.2 use
the same internal operation. Their coercion guards and return values
differ. The internal operation is an explicit parameter for exotic
objects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Prototypes.Change

inductive API where
  | object | reflect | legacy
  deriving Repr, DecidableEq, Lean.ToExpr

variable {S : Type}

def finish (api : API) (i : ObjectId) (r : Outcome S Bool) : Outcome S Value :=
  match api with
  | .reflect => r.map (fun b => .primitive (.flag b))
  | .object => strictResult (.object i) r
  | .legacy => strictResult .undef r

def noUpdate (api : API) (h : Heap S) (x y : Value) : Outcome S Value :=
  match x,api with
  | .primitive .undef,_ | .primitive .null,_ | _,.reflect => (.typeError,h)
  | _,.legacy => (.normal .undef,h)
  | _,.object => if (decode y).isSome then (.normal x,h) else (.typeError,h)

def runWith (setLink : Setter S) (api : API) (h : Heap S) (x y : Value) :
    Option (Outcome S Value) :=
  match x,decode y with
  | .object i,some p => (setLink h i p).map (finish api i)
  | _,_ => some (noUpdate api h x y)

def run (root : ObjectId) (api : API) (h : Heap S) (x y : Value) :=
  runWith (update root) api h x y

def Applied (root : ObjectId) (api : API) (h : Heap S) (x y : Value)
    (answer : Outcome S Value) : Prop :=
  match x,decode y with
  | .object i,some p => ∃ out, Changed root h i p out ∧ answer = finish api i out
  | _,_ => answer = noUpdate api h x y

variable {h t : Heap S} {x y : Value} {api : API} {root i : ObjectId}
  {p : Option ObjectId} {answer : Outcome S Value}

theorem applied (ok : run root api h x y = some answer) : Applied root api h x y answer := by
  unfold run runWith at ok
  unfold Applied
  cases x with
  | primitive | symbol => exact (Option.some.inj ok).symm
  | object i =>
    cases d : decode y with
    | none => rw [d] at ok;exact (Option.some.inj ok).symm
    | some p =>
      rw [d] at ok
      change (update root h i p).map (finish api i) = some answer at ok
      cases u : update root h i p with
      | none => rw [u] at ok;cases ok
      | some out => rw [u] at ok; exact ⟨out,updated u,(Option.some.inj ok).symm⟩

theorem object_ordinary (other : i ≠ root) (h : Heap S) (v : Value) :
    run root .object h (.object i) v = objectSet Proxies.inert h (.object i) v := by
  unfold run runWith objectSet
  cases d : decode v with
  | none => simp only [noUpdate,d];rfl
  | some p => simp only [ordinary,update,ite_eq_right other];rfl

theorem reflect_ordinary (other : i ≠ root) (h : Heap S) (v : Value) :
    run root .reflect h (.object i) v =
      (reflect Proxies.inert h (.object i) v).map (fun r => r.map (fun b => .primitive (.flag b))) := by
  unfold run runWith reflect
  cases d : decode v with
  | none => rfl
  | some p => simp only [ordinary,update,ite_eq_right other];rfl

theorem legacy_ordinary (other : i ≠ root) (h : Heap S) (v : Value) :
    run root .legacy h (.object i) v = legacySetter Proxies.inert h (.object i) v := by
  unfold run runWith legacySetter
  cases d : decode v with
  | none => rfl
  | some p => simp only [ordinary,update,ite_eq_right other];rfl

theorem refused (no : update root h i p = some (.normal false,t)) :
    t = h ∧
    run root .reflect h (.object i) (encode p) = some (.normal (.primitive (.flag false)),h) ∧
    run root .object h (.object i) (encode p) = some (.typeError,h) ∧
    run root .legacy h (.object i) (encode p) = some (.typeError,h) := by
  have eq : t = h := (updated no).denied rfl
  cases eq
  simp only [run,runWith,decode_encode,no]
  exact ⟨True.intro,rfl,rfl,rfl⟩

theorem invalid_proposal (root i : ObjectId) (h : Heap S) (bad : decode y = none) :
    run root .reflect h (.object i) y = some (.typeError,h) ∧
    run root .object h (.object i) y = some (.typeError,h) ∧
    run root .legacy h (.object i) y = some (.normal .undef,h) := by
  simp only [run,runWith,bad,noUpdate]
  exact ⟨True.intro,rfl,True.intro⟩

theorem set_error (setLink : Setter S) (bad : setLink h i p = some (.throwValue err,t))
    (api : API) :
    runWith setLink api h (.object i) (encode p) = some (.throwValue err,t) := by
  simp only [runWith,decode_encode,bad]
  cases api <;> rfl

end JsProof.Objects.Prototypes.Change
