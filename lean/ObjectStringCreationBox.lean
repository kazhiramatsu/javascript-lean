import ObjectStringCreation
import ObjectStringFactory
import ObjectStringEntries

/-! The direct constructor path reads its current object-valued
prototype only after successful conversion. A non-configurable
length and immutable UTF-16 indices come from the String exotic
model. An abrupt conversion performs neither lookup nor allocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Creation
open Values (Text)
variable {S : Type}

structure Realm (S : Type) where
  ops : Ops S
  getter : Calls S
  keys : Factory.Keys
  ctor : ObjectId
  remember : S → ObjectId → Value → S

def box (r : Realm S) (h : Heap S) (s : Text) : Option (Outcome S Value) := do
  let (parent,t) ← Factory.read r.getter r.keys h r.ctor
  let (.normal i,u) ← Assign.freshBox (fun _ => some parent) r.remember t
    (.primitive (.text s)) | none
  return (.normal (.object i),u)

def Boxed (r : Realm S) (h : Heap S) (s : Text) (i : ObjectId) (u : Heap S) :=
  ∃ parent t o, Factory.Read r.getter r.keys h r.ctor parent t ∧
    Assign.freshBox (fun _ => some parent) r.remember t (.primitive (.text s)) =
      some (.normal i,u) ∧
    t.node i = none ∧ u.node i = some o ∧ o.prototype = some parent ∧
    u.extra = r.remember t.extra i (.primitive (.text s)) ∧
    (∀ j old, t.node j = some old → u.node j = some old) ∧
    s.length ≤ Arrays.maxLength ∧ Text.Valid s ∧
    ∀ k, o.own k = StringIndex.own s (StringIndex.base (some parent) s) k

theorem boxed {r : Realm S} (ok : box r h s = some out) :
    ∃ i u, out = (.normal (.object i),u) ∧ Boxed r h s i u := by
  obtain ⟨⟨parent,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨result,made,done⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,o,raw,normal,fresh,present,extra,other⟩ := Assign.freshBox_effect made
  obtain ⟨c,u⟩ := result
  change c = .normal i at normal
  subst c
  cases done
  have agree := StringIndex.wrapper raw
  rw [Assign.wrapper] at raw
  split at raw
  next good =>
    cases raw
    have size : s.length ≤ 9007199254740991 := Nat.le_trans good.1 (by decide)
    exact ⟨i,u,rfl,parent,t,_,Factory.read_iff.mp read,made,fresh,present,rfl,extra,other,
      good.1,(allowed_iff.mp ((Bool.and_eq_true ..).mpr ⟨good.2,decide_eq_true size⟩)).1,agree⟩
  next => cases raw

theorem Boxed.run {r : Realm S} (ok : Boxed r h s i u) :
    box r h s = some (.normal (.object i),u) := by
  obtain ⟨parent,t,_,read,made,_⟩ := ok
  refine Assign.bind_some_iff.mpr ⟨(parent,t),Factory.read_iff.mpr read,?_⟩
  exact Assign.bind_some_iff.mpr ⟨_,made,rfl⟩

def finish (r : Realm S) (construct : Bool) : Outcome S Text → Option (Outcome S Value)
  | (.typeError,h) => some (.typeError,h)
  | (.throwValue e,h) => some (.throwValue e,h)
  | (.normal s,h) => if construct then box r h s else some (.normal (.primitive (.text s)),h)

inductive Finished (r : Realm S) : Bool → Outcome S Text → Outcome S Value → Prop where
  | failed : Finished r mode (.typeError,h) (.typeError,h)
  | thrown : Finished r mode (.throwValue e,h) (.throwValue e,h)
  | primitive : Finished r false (.normal s,h) (.normal (.primitive (.text s)),h)
  | instanceValue : Boxed r h s i t → Finished r true (.normal s,h) (.normal (.object i),t)

def run (r : Realm S) (h : Heap S) (mode : Bool) (arg : Input) :=
  (convert r.ops h mode arg).bind (finish r mode)

def Executed (r : Realm S) (h : Heap S) (mode : Bool) (arg : Input) (out : Outcome S Value) :=
  ∃ intermediate, Converted r.ops h mode arg intermediate ∧ Finished r mode intermediate out

theorem executed {r : Realm S} (ok : run r h mode arg = some out) :
    Executed r h mode arg out := by
  obtain ⟨⟨result,u⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
  refine ⟨_,convert_iff.mp hit,?_⟩
  cases result with
  | typeError => cases tail;exact .failed
  | throwValue => cases tail;exact .thrown
  | normal s =>
    cases mode with
    | false => cases tail;exact .primitive
    | true =>
      obtain ⟨_,_,rfl,made⟩ := boxed tail
      exact .instanceValue made

theorem run_iff {r : Realm S} :
    run r h mode arg = some out ↔ Executed r h mode arg out := by
  refine ⟨executed,?_⟩
  rintro ⟨v,conv,done⟩
  rw [run,convert_iff.mpr conv]
  cases done with
  | failed | thrown | primitive => rfl
  | instanceValue proof => exact proof.run

theorem deterministic {r : Realm S}
    (a : Executed r h mode arg left) (b : Executed r h mode arg right) : left = right :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem before_allocation {r : Realm S}
    (bad : convert r.ops h true arg = some (.throwValue e,t)) :
    run r h true arg = some (.throwValue e,t) := by rw [run,bad];rfl

theorem no_symbol_box (r : Realm S) (h : Heap S) (i : SymbolId) (d : Option Text) :
    run r h true (.supplied (.symbol i) d) = some (.typeError,h) := rfl

end JsProof.Objects.Strings.Creation
