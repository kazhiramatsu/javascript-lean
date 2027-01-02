import JModelArrayOfMethods

/-!
Run setup and observations on the real stores. A successful value
observation leaves its array intact. The verifyProperty script instead
performs two assignments and then erases the tested element.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects Test262
open ArrayOf (State Memory Builder Trial Expected poison observed)
open Flow.Linear (Code effect store fetch insist)
open IteratorBuild.Id (arrayProto customProto)
open Assign (indexKey)

def poisonAt (i : Nat) : Code Memory Unit :=
  .read fun h => fetch (h.node i) fun o =>
    if i = arrayProto then
      fetch (Arrays.lengthOf o) fun pair =>
        fetch (Arrays.element o pair.1 pair.2 (indexKey 0) poison) fun obj =>
          .write (h.setNode i obj) (.done ())
    else Flow.Linear.require (i = customProto) <|
      fetch (Objects.Properties.define o (indexKey 0) poison) fun obj =>
        .write (h.setNode i obj) (.done ())

theorem poisonAt_effect (i h) : store (poisonAt i) h = ArrayOf.install h i := by
  rw [poisonAt,Flow.Linear.store_read,ArrayOf.install]
  apply Flow.Linear.store_lookup
  intro o
  by_cases hit : i = arrayProto
  · rw [ite_eq_left hit,ite_eq_left hit]
    apply Flow.Linear.store_lookup
    rintro ⟨_,_⟩
    exact Flow.Linear.store_lookup fun _ => rfl
  · rw [ite_eq_right hit,ite_eq_right hit,Flow.Linear.store_require]
    exact Flow.Linear.continue_eq fun _ => Flow.Linear.store_lookup fun _ => rfl

def prepare (p : Trial) : Code Memory Unit :=
  .read fun h => insist (!h.extra.bad && h.extra.raised.isNone)
    (if p.poison then poisonAt p.builder.proto else .done ())

theorem guard_store {W : Type} (b : Bool) (k : Code W Unit) (h : W) :
    store (insist b k) h = ((guard b : Option Unit) >>= fun _ => store k h) := by
  cases b <;> rfl

theorem prepare_effect (p h) : store (prepare p) h = p.prepare h := by
  rw [prepare,Flow.Linear.store_read,guard_store,Trial.prepare]
  apply Flow.Linear.continue_eq
  intro _
  cases p.poison with
  | false => rfl
  | true => exact poisonAt_effect ..

def values (b : Builder) (i : ObjectId) : List ArrayOf.Observation → Code Memory Unit
  | [] => .done ()
  | q::qs => .read fun h => insist (observed h b i q) (values b i qs)

theorem values_effect (b i qs h) : store (values b i qs) h =
    (ArrayOf.accepted h b i (.values qs)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [values,Flow.Linear.store_read,guard_store,ih,ArrayOf.accepted,ArrayOf.accepted,List.all_cons]
    cases observed h b i q <;> rfl

def verify (i : ObjectId) (n : Nat) : Code Memory Unit :=
  .read fun h =>
    fetch (h.node i) fun o =>
      let old := Iteration.ArrayFrom.index n
      let k := Key.string [48]
      if o.own k = some (.fresh old) then
        let changed := o.put k (.fresh (IteratorBuild.trial n))
        .write (h.setNode i changed) <| .read fun t =>
          let restored := changed.put k (.fresh old)
          .write (t.setNode i restored) <| .read fun u =>
            .write (u.setNode i (restored.erase k)) (.done ())
      else .blocked "descriptor mismatch"

theorem verify_effect (i n h) : store (verify i n) h =
    CopyScripts.verify h i [48] (Iteration.ArrayFrom.index n) (IteratorBuild.trial n) := by
  rw [verify,Flow.Linear.store_read,CopyScripts.verify]
  apply Flow.Linear.store_lookup
  intro o
  dsimp only
  by_cases matchKey : o.own (.string [48]) = some (.fresh (Iteration.ArrayFrom.index n))
  · rw [ite_eq_left matchKey,ite_eq_left matchKey]; rfl
  · rw [ite_eq_right matchKey,ite_eq_right matchKey]; rfl

def inspect (p : Trial) (i : ObjectId) : Code Memory Unit :=
  match p.check with
  | .values qs => values p.builder i qs
  | .descriptor n => verify i n
  | .throws _ => .blocked "expected abrupt completion"

theorem inspect_effect (p i h) :
    store (inspect p i) h = ArrayOf.accepted h p.builder i p.check := by
  unfold inspect
  cases p.check with
  | values => exact values_effect ..
  | descriptor => exact verify_effect ..
  | throws => rfl

end JsProof.JSCert.Registered.ArrayOfVM
