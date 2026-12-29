import Test262StackProbeJSON
import Test262StackProbeDescriptor

/-!
All selected constructor iterations run on successive heaps. Only temporary values that cannot escape are projected out. The index test distinguishes exactly the -1 result for absence. The only name lists are [] and [message].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

def OwnChecks (u : Store) (i : ObjectId) (f : Family) (s : Text) :=
  u.node i = some (object f s) ∧ (object f s).own key = none ∧
    (f ≠ .error → Lineage.direct u i = some (.normal (.object (address f)),u) ∧
      u.node (address f) = some (fields f) ∧ (fields f).own key = none) ∧
    Search u i key (depth f) (some ⟨home,Realm.local_.desc⟩) ∧
    u.node home = some Realm.local_.prototype ∧
    Realm.local_.prototype.own key = some (.accessor (some getter) (some setter) false true) ∧
    (desc u).node u.nodes.length = some current ∧
    ∀ r : Role, Get unused (desc u) u.nodes.length (varKey r.word) (.object u.nodes.length) 1
      (.normal (.object (Realm.local_.fn r)),desc u) ∧ GeneratorMeta.Role.builtIn.callable = true

theorem Made.own_checks (ok : Made h f s i u) : OwnChecks u i f s := by
  refine ⟨ok.node,(own _ _).2.1,?_,ok.lookup,ok.frame.original.home,ok.frame.original.own,
    (projected ok.frame).2.2.1,fun r => ⟨(projected ok.frame).2.2.2.2.2 r,rfl⟩⟩
  intro ne
  refine ⟨?_,ok.frame.proto f,?_⟩
  · rw [Lineage.direct,ok.node]; rfl
  · rw [fields,ite_eq_right ne]
    rfl

def index (k : Text) : List Text → Int
  | [] => -1
  | x::xs =>
    if k = x then 0 else
    let rest := index k xs
    if rest < 0 then -1 else rest+1

def EnumChecks (u : Store) (i : ObjectId) (f : Family) (s : Text) :=
  u.node i = some (object f s) ∧
    index k (keys (object f s)) = -1 ∧ index k (ForIn.names (object f s)) = -1 ∧
    ForIn.Walk ForIn.still u (ForIn.start i) [] u ∧
    (object f s).own key = none ∧ u.node home = some Realm.local_.prototype ∧
    Realm.local_.prototype.own key = some Realm.local_.desc ∧
    Realm.local_.desc.enumerable = false ∧
    JSONWrite.Starts json 1 {} 0 u (.object i) (.normal (some (ascii "{}")),wrap u i) ∧
    Copied (wrap u i) i s (place (wrap u i) false blank).2

theorem Made.enum_checks (ok : Made h f s i u) : EnumChecks u i f s :=
  ⟨ok.node,rfl,rfl,ok.loop,(own _ _).2.1,ok.frame.original.home,ok.frame.original.own,
    rfl,formatted ok.frame ok.node,copied (ErrorIdentity.place_preserves false _ ok.node)⟩

def next (names : Bool) (u : Store) (i : ObjectId) : Store :=
  if names then (place (wrap u i) false blank).2 else desc u

inductive Each (names : Bool) (s : Text) : Store → List Family → Store → Prop where
  | done : Each names s h [] h
  | step : Made h f s i u → (if names then EnumChecks u i f s else OwnChecks u i f s) →
      Each names s (next names u i) fs t → Each names s h (f::fs) t

theorem visit (names : Bool) (s : Text) (fs : List Family) (ok : Frame h) :
    ∃ t, Each names s h fs t ∧ Frame t := by
  induction fs generalizing h with
  | nil => exact ⟨h,.done,ok⟩
  | cons f fs ih =>
    have made := make ok f s
    have stable : Frame (next names (place h true (object f s)).2 h.nodes.length) := by
      cases names with
      | false => exact made.frame.placed false current
      | true => exact (made.frame.placed false (Reviver.root 0 (.object h.nodes.length))).placed false blank
    obtain ⟨t,more,last⟩ := ih stable
    refine ⟨t,.step made ?_ more,last⟩
    cases names with
    | false => exact made.own_checks
    | true => exact made.enum_checks

end JsProof.Test262.StackProbe
