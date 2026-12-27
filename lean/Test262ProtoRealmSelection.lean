import Test262ProtoRealmSyntax

/-!
§10.1.14 and §7.3.24. The newTarget is an ordinary function created
in its own realm. Its mutable data property and [[Realm]] are separate.
The heap projection suffices for its one observable own key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Link where
  | supplied (id : ObjectId)
  | intrinsic (realm : Origin) (name : Intrinsic)
  deriving Repr, DecidableEq

structure Actor where
  realm : Origin
  current : V
  deriving Repr

def Actor.object (a : Actor) : Object :=
  {properties := [(key "prototype",.data a.current true false false)]}

def Actor.heap (a : Actor) : Store := {extra := (),nodes := [a.object]}

def Actor.update (a : Actor) (v : V) : Actor := {a with current := v}

def Actor.choose (a : Actor) (base : Intrinsic) : Link :=
  match a.current with
  | .object i => .supplied i
  | .primitive _ | .symbol _ => .intrinsic a.realm base

theorem read_target (a : Actor) (call : Calls Unit) :
    Get call a.heap 0 (key "prototype") (.object 0) 1 (.normal a.current,a.heap) :=
  ⟨some ⟨0,.data a.current true false false⟩,.own rfl rfl,.data⟩

theorem update_target (a : Actor) (v : V) (call : Calls Unit) :
    Set call a.heap 0 (key "prototype") v (.object 0) 1
      (.normal true,(a.update v).heap) :=
  ⟨some ⟨0,.data a.current true false false⟩,.own rfl rfl,.data
    (.replace (h := a.heap) (o := a.object) (i := 0) (k := key "prototype")
      (v := v) (old := a.current) (e := false) (c := false) rfl rfl)⟩

theorem update_preserves_realm (a : Actor) (v : V) : (a.update v).realm = a.realm := rfl

def NonObject : V → Prop
  | .primitive _ | .symbol _ => True
  | .object _ => False

inductive Select (call : Calls Unit) (a : Actor) (base : Intrinsic) : Link → Prop where
  | object (i : ObjectId) :
    Get call a.heap 0 (key "prototype") (.object 0) 1 (.normal (.object i),a.heap) →
    Select call a base (.supplied i)
  | fallback (v : V) :
    Get call a.heap 0 (key "prototype") (.object 0) 1 (.normal v,a.heap) →
    NonObject v → Select call a base (.intrinsic a.realm base)

theorem target_exact {a : Actor} {call v}
    (got : Get call a.heap 0 (key "prototype") (.object 0) 1 (.normal v,a.heap)) :
    a.current = v := by
  have eq := Option.some.inj ((get_iff.mp (read_target a call)).symm.trans (get_iff.mp got))
  exact Objects.Completion.normal.inj (Prod.mk.inj eq).1

theorem select_iff {a : Actor} {base out} (call : Calls Unit) :
    a.choose base = out ↔ Select call a base out := by
  constructor
  · intro ok
    subst out
    have got := read_target a call
    rw [Actor.choose]
    cases value : a.current <;> rw [value] at got
    case object i => exact .object i got
    all_goals exact .fallback _ got trivial
  · intro ok
    cases ok with
    | object i got => rw [Actor.choose,target_exact got]
    | fallback v got nonobject =>
      rw [Actor.choose,target_exact got]
      cases v with
      | object => cases nonobject
      | primitive | symbol => rfl

theorem selected_unique {a b i j c}
    (first : Select c a b i) (second : Select c a b j) :
    i = j := ((select_iff c).mpr first).symm.trans ((select_iff c).mpr second)

theorem fallback_all (a : Actor) {v : V} (nonobject : NonObject v) (b : Intrinsic) :
    (a.update v).choose b = .intrinsic a.realm b := by
  cases v with
  | object => cases nonobject
  | primitive | symbol => rfl

theorem foreign_separate (a : Actor) (foreign : a.realm = .foreign) {v : V}
    (nonobject : NonObject v) (x y : Intrinsic) :
    (a.update v).choose x ≠ .intrinsic .current y := by
  rw [fallback_all a nonobject,foreign]
  intro eq
  cases eq

theorem object_wins (a : Actor) (i : ObjectId) (b : Intrinsic) :
    (a.update (.object i)).choose b = .supplied i := rfl
end JsProof.Test262.ProtoRealm
