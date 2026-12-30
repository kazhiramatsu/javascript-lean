import Test262TemporalRejectTextCall

/-!
Preserve the bound operand through multiple comparisons. The
duration arrays are allocated once and every iteration reads both
the current length and its own index before conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

variable {S : Type} {r : Realm} {w : World S} {i a len n : Nat} {xs : List Row}

def item (x : Text) : Entry := ⟨.literal x,.direct⟩

inductive Loop (strict : Bool) (r : Realm) (a len : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {start j} : Bound start a len → j = len → Loop strict r a len start j [] start
  | next {start mid out j arg rest} :
      Bound start a len → j < len → Reads start.heap a (indexKey j) (text arg) →
      Call strict r factory 0 (item arg) start mid →
      Loop strict r a len mid (j+1) rest out →
      Loop strict r a len start j (.single arg::rest) out

theorem loop (strict : Bool) (live : Live r factory w)
    (stable : ∀ u, w.extendsHeap u → Bound u a len ∧ Loaded u a n xs)
    (count : n + xs.length = len) (ok : xs.all eligible = true) :
    ∃ t, Loop strict r a len w n xs t ∧ w.extendsHeap t := by
  have base := stable _ (World.unchanged _)
  induction xs generalizing w n with
  | nil => exact ⟨_,.done base.1 count,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases x with
    | pair | triple => exact False.elim (Bool.false_ne_true ok.1)
    | single arg =>
      have shared : Shared r w factory none 0 := fun h => by cases h
      obtain ⟨u,one,kept⟩ := call (e := item arg) strict live shared rfl ok.1
      have later : ∀ t, u.extendsHeap t → Bound t a len ∧ Loaded t a (n+1) xs := by
        intro t ext
        obtain ⟨fixed,loaded⟩ := stable t (World.append kept ext)
        cases loaded with
        | cons _ _ tail => exact ⟨fixed,tail⟩
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at count
      obtain ⟨t,rest,pres⟩ := ih (live.preserved kept) later count ok.2 (later _ (World.unchanged _))
      have lt := Nat.lt_of_succ_le (Nat.le.intro count)
      cases base.2 with
      | cons hit value _ =>
        cases value
        exact ⟨_,.next base.1 lt hit one rest,World.append kept pres⟩

def Executed (strict : Bool) (p : Program) (r : Realm) (w : World S) : Prop :=
  match p.body with
  | .statements items =>
    items.isEmpty = false ∧ ∃ i u t, Setup r w p.binding i u ∧
      Calls strict r p.site i u items t ∧ w.extendsHeap t
  | .loop rows =>
    rows.isEmpty = false ∧ p.site = factory ∧ p.binding = none ∧
    ∃ a u t, Built r w rows a u ∧ Loop strict r a rows.length u 0 rows t ∧ w.extendsHeap t

theorem execute (strict : Bool) {p : Program} (live : Live r p.site w)
    (ready : TemporalInvalid.prepared p.site p.binding = true) (ok : bodyOK p = true) :
    Executed strict p r w := by
  obtain ⟨⟨f,op⟩,b,body⟩ := p
  cases body with
  | statements entries =>
    simp only [bodyOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨i,u,init,shared,pres⟩ := TemporalInvalid.setup (s := ⟨f,op⟩) (b := b) r w ready
    have current : Live r ⟨f,op⟩ u := live.preserved pres
    obtain ⟨t,run,kept⟩ := calls strict current shared ok.2
    exact ⟨ok.1,_,_,_,init,run,World.append pres kept⟩
  | loop rows =>
    simp only [bodyOK,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,empty⟩,used⟩,small⟩,all⟩ := ok
    obtain ⟨j,u,lit,stable,pres⟩ := TemporalInvalid.build (xs := rows) r w small
    obtain ⟨t,run,kept⟩ := loop strict (a := j) (n := 0) (len := rows.length)
      (live.preserved pres) stable (Nat.zero_add _) all
    exact ⟨used,rfl,Option.isNone_iff_eq_none.mp empty,_,_,_,lit,run,World.append pres kept⟩

end JsProof.Test262.TemporalRejectText
