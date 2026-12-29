import Test262ThisAccessorSetup

/-!
The accessor receives the original receiver. The getter returns this. The setter writes this to the outer mutable cell and implicitly returns undefined. The standard Set transition discards that return. An arbitrary fallback for out-of-fragment calls is quantified out of the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

def boxing := Objects.Assign.freshBox realm.wrapperPrototype ObjectBox.remember
def active := bindThis boxing global
abbrev Calls := Objects.Calls ObjectBox.State

def handler (fallback : Calls) (strict : Bool) (fn : ObjectId) (op : Op) : Calls :=
  fun requested v args h =>
    if requested = fn then
      match active strict h v with
      | some (bound,t) =>
        match op,args with
        | .read,[] => (.normal bound,t)
        | .write ..,[_] => (.normal .undef,put t "x" bound)
        | _,_ => fallback requested v args h
      | none => fallback requested v args h
    else fallback requested v args h

theorem getter {mode h v bound t} (ok : active mode h v = some (bound,t))
    (fallback : Calls) (fn : ObjectId) :
    handler fallback mode fn .read fn v [] h = (.normal bound,t) := by
  rw [handler,ite_eq_left rfl,ok]

theorem setter {mode h v bound t} (ok : active mode h v = some (bound,t))
    (fallback : Calls) (fn old incoming) (x : V) :
    handler fallback mode fn (.write old incoming) fn v [x] h =
      (.normal .undef,put t "x" bound) := by
  rw [handler,ite_eq_left rfl,ok]

theorem reads {h i key n fn s e c mode v bound t owner}
    (found : Objects.search h i key n = some (some ⟨owner,.accessor (some fn) s e c⟩))
    (bind : active mode h v = some (bound,t)) (fallback : Calls) :
    Objects.Get (handler fallback mode fn .read) h i key v n (.normal bound,t) := by
  refine ⟨_,Objects.search_iff.mpr found,?_⟩
  rw [← getter bind fallback fn]
  exact .getter

theorem writes {h i key n fn g e c mode v bound t owner}
    (found : Objects.search h i key n = some (some ⟨owner,.accessor g (some fn) e c⟩))
    (bind : active mode h v = some (bound,t)) (old incoming) (fallback : Calls) :
    Objects.Set (handler fallback mode fn (.write old incoming)) h i key
      (num incoming) v n (.normal true,put t "x" bound) := by
  refine ⟨_,Objects.search_iff.mpr found,?_⟩
  change Objects.Write _ _ _ _ _ _
    (Objects.Outcome.map (fun _ => true) (.normal Objects.Value.undef,put t "x" bound))
  rw [← setter bind fallback fn old incoming (num incoming)]
  exact .setter

def change (s : Start) : Op → World
  | .read => s.heap
  | .write .. => put s.heap "x" (.object s.owner)

def effect (strict : Bool) (s : Start) (op : Op) (t : World) :=
  ∀ fallback, match op with
    | .read => Objects.Get (handler fallback strict s.fn op) s.heap s.owner (key "foo")
        (.object s.owner) 1 (.normal (.object s.owner),t)
    | .write _ incoming => Objects.Set (handler fallback strict s.fn op) s.heap s.owner (key "foo")
        (num incoming) (.object s.owner) 1 (.normal true,t) ∧
        ObjectBox.lookup t "x" = some (.object s.owner)

theorem original {source op s} (ok : setup source op = some s) (access : source ≠ .prototype)
    (strict : Bool) : effect strict s op (change s op) := by
  obtain ⟨r,_,made,_,_,_,_,found⟩ := installed source op
  cases Option.some.inj (ok.symm.trans made)
  have pos : source.slot = key "foo" := by cases source <;> first | rfl | contradiction
  rw [pos] at found
  have bound : active strict s.heap (.object s.owner) = some (.object s.owner,s.heap) :=
    Objects.ArrayCallback.object_this
  intro fallback
  cases op with
  | read => exact reads found bound fallback
  | write old incoming => exact ⟨writes found bound old incoming fallback,rfl⟩

theorem mutation {source old incoming s} (ok : setup source (.write old incoming) = some s)
    (access : source ≠ .prototype) (strict : Bool) :
    let t := change s (.write old incoming)
    effect strict s (.write old incoming) t ∧ t.nodes = s.heap.nodes ∧
      ObjectBox.lookup s.heap "x" = some (num old) ∧
      ObjectBox.lookup t "x" = some (.object s.owner) ∧
      ObjectBox.lookup s.heap "x" ≠ ObjectBox.lookup t "x" := by
  obtain ⟨r,_,made,_,_,_,before,_⟩ := installed source (.write old incoming)
  cases Option.some.inj (ok.symm.trans made)
  exact ⟨original ok access strict,rfl,before,rfl,by
    intro eq
    rw [before] at eq
    change some (num old) = some (Objects.Value.object s.owner) at eq
    cases eq⟩

end JsProof.Test262.ThisAccessor
