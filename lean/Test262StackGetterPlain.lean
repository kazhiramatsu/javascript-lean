import Test262StackGetterRealm

/-!
Only [[ErrorData]] is reachable from the getter. The sixteen non-error allocations retain their kind but project out unrelated slots, Date's numeric payload and non-observed prototypes. The zero-argument promise executor returns immediately and schedules no reactions. Two further objects inherit directly from Error.prototype, one with a shadowing data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGetter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

inductive Origin where
  | plain | bare | array | function | regexp | date | bool | number | string
  | buffer | map | set | weakMap | weakSet | promise | int8
  deriving Repr, Lean.ToExpr, DecidableEq

def origins : List Origin :=
  [.plain,.bare,.array,.function,.regexp,.date,.bool,.number,.string,
    .buffer,.map,.set,.weakMap,.weakSet,.promise,.int8]

def Origin.view : Origin → Object
  | .bare => {}
  | .array => ErrorIdentity.emptyList .here
  | .function => {prototype := some 1}
  | .regexp => {prototype := some 60}
  | _ => {prototype := some 0}

inductive Build : Store → List Origin → Store → List ObjectId → Prop where
  | done : Build h [] h []
  | cons : Build (place h false tag.view).2 tags t ids →
      Build h (tag::tags) t (h.nodes.length::ids)

theorem Build.length (ok : Build h tags t ids) : ids.length = tags.length := by
  induction ok with
  | done => rfl
  | cons _ ih => exact congrArg Nat.succ ih

theorem Build.keeps (ok : Build h tags t ids) : Extends h t := by
  induction ok with
  | done => exact .refl _
  | cons _ ih => exact (Extends.add _ _ _).trans ih

theorem Build.skips (ok : Build h tags t ids) (ready : Frame h) (mem : i ∈ ids) :
    ∀ render, getStack render t (.object i) = (.normal .undef,t) := by
  induction ok with
  | done => cases mem
  | @cons h _ _ _ tag more ih =>
    cases mem with
    | head =>
      have lt := Heap.node_lt (ErrorIdentity.place_node h false tag.view)
      exact noString ((more.keeps.brand _ lt).trans (ready.live.fresh false tag.view))
    | tail _ hit => exact ih (ready.placed _ _) hit

theorem prepare (ok : Frame h) (tags : List Origin) :
    ∃ t ids, Build h tags t ids ∧ Frame t := by
  induction tags generalizing h with
  | nil => exact ⟨_,_,.done,ok⟩
  | cons tag tags ih =>
    obtain ⟨t,ids,next,ready⟩ := ih (ok.placed false tag.view)
    exact ⟨_,_,.cons next,ready⟩

def fake : Object := {prototype := some home}

def Imposters (h : Store) (s : Text) :=
  let i := h.nodes.length
  let u := (place h false fake).2
  let j := u.nodes.length
  let t := (place u false fake).2
  let y := t.setNode j (fake.put key (.fresh (text s)))
  (∀ r, getStack r u (.object i) = (.normal .undef,u)) ∧
    Objects.Properties.Applies .object t j key (.full (.fresh (text s))) (.normal (.object j),y) ∧
    (∀ r, Get (callbacks r) y j key (.object j) 1 (.normal (text s),y) ∧
      getStack r y (.object j) = (.normal .undef,y))

theorem imposters (ok : Frame h) (s : Text) : Imposters h s := by
  let u := (place h false fake).2
  have n := ErrorIdentity.place_node u false fake
  have changed := Heap.node_setNode n (fake.put key (.fresh (text s)))
  have no := (ok.placed false fake).live.fresh false fake
  exact ⟨noString (ok.live.fresh false fake),
    .write n (Objects.Properties.define_iff.mp rfl),fun r =>
      ⟨⟨_,.own changed (Object.own_put _ _ _),.data⟩,noString ((ErrorIdentity.ignores_properties
        (place u false fake).2 (.object u.nodes.length) u.nodes.length (fake.put key (.fresh (text s)))).trans no) r⟩⟩

def Plain (s : Text) :=
  ∃ t ids, Build start origins t ids ∧ ids.length = 16 ∧
    (∀ i ∈ ids, ∀ r, getStack r t (.object i) = (.normal .undef,t)) ∧ Imposters t s

theorem plain (s : Text) : Plain s := by
  obtain ⟨t,ids,run,after⟩ := prepare initial origins
  exact ⟨_,_,run,run.length,fun _ mem => run.skips initial mem,imposters after s⟩

end JsProof.Test262.StackGetter
