import Test262JSONMethodState

/-! Enter a closed native-fragment function body with the exact
receiver and actual arguments. Allocation, conversion exits and
throws are sequenced after recording the event. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMethodCall
open Objects
open GeneratorMeta (V)
open JSONMethodBody (Code Exit select safe)
open JSONMethodState (State Info asPlain record literal build raise)
open JSONStringValue (Term)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def closed : Nat → Term → Bool
  | 0,_ => false
  | _+1,.variableRef _ => false
  | n+1,.array slots => slots.all (fun x => x.all (closed n))
  | n+1,.record props => props.all (fun kv => closed n kv.2)
  | _+1,_ => true

def finish (s : State) : Exit → Option (Outcome Info V)
  | .fail => some (raise s)
  | .value expr => do
    guard (safe 64 expr && closed 64 expr)
    let (v,t) ← literal s expr
    return (.normal v,t)
  | .fresh factory => do
    let (v,t) ← build s factory
    return (.normal v,t)

def enter (s : State) (code : Code) (args : List V) : Option (Outcome Info V) := do
  match ← select code args with
  | .inl unchanged => return (.normal unchanged,s)
  | .inr result => finish s result

def call (s : State) (id : ObjectId) (receiver : V) (args : List V) : Option (Outcome Info V) :=
  let t := record s id receiver args
  match JSONMethodState.lookup s id with
  | some code => enter t code args
  | none => if JSONStringRealm.callable (asPlain s) id then some (.normal .undef,t) else none

inductive Finishes (s : State) : Exit → Outcome Info V → Prop where
  | fail : Finishes s .fail (raise s)
  | value : safe 64 expr = true → closed 64 expr = true → literal s expr = some (v,t) →
      Finishes s (.value expr) (.normal v,t)
  | fresh : build s factory = some (v,t) → Finishes s (.fresh factory) (.normal v,t)

theorem finished {s body out} (ok : finish s body = some out) : Finishes s body out := by
  cases body with
  | fail => cases ok; exact .fail
  | value expr =>
    obtain ⟨_,allowed,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,eval,ok⟩ := bind_some_iff.mp ok
    obtain ⟨valid,noRefs⟩ := Bool.and_eq_true_iff.mp (acceptedGuard allowed)
    cases ok
    exact .value valid noRefs eval
  | fresh factory =>
    obtain ⟨⟨v,t⟩,built,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .fresh built

inductive Entered (s : State) (code : Code) (args : List V) : Outcome Info V → Prop where
  | skipped : select code args = some (.inl x) → Entered s code args (.normal x,s)
  | body : select code args = some (.inr result) →
      Finishes s result out → Entered s code args out

theorem called {s i receiver args code out}
    (defined : JSONMethodState.lookup s i = some code)
    (ok : call s i receiver args = some out) : Entered (record s i receiver args) code args out := by
  rw [call,defined] at ok
  obtain ⟨answer,selected,ok⟩ := bind_some_iff.mp ok
  cases answer with
  | inl v => cases ok; exact .skipped selected
  | inr result => exact .body selected (finished ok)

def conversion : Conversion.Operations Info where
  get s i key := do
    let o ← s.node i
    guard ((o.own key).isSome)
    Objects.get JSONMethodState.getter s i key (.object i) s.nodes.length
  callable s v := match v with
    | .object i => JSONStringRealm.callable (asPlain s) i
    | _ => false
  call s method receiver args := match method with
    | .object i => call s i receiver args
    | _ => none

theorem conversion_read {s i k out} (ok : conversion.get s i k = some out) :
    Get JSONMethodState.getter s i k (.object i) s.nodes.length out := by
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,_,step⟩ := bind_some_iff.mp ok
  exact get_iff.mpr step

end JsProof.Test262.JSONMethodCall
