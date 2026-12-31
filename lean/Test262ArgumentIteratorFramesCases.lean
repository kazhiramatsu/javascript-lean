import Test262ArgumentIteratorFramesCase

/-! Each function starts in its own fresh activation. It cannot inspect a preceding activation or write an outer binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

def Named (m : Frame) (s : Text) :=
  ∃ j, target m = some (.object j) ∧
    ∀ call, Get call (project m) j (key "name") (.object j) (project m).nodes.length
      (.normal (.primitive (.text s)),project m)

def Tried (q : Actuals) (m : Frame) : Query → Prop
  | .has b => Has m b
  | .method => Original m
  | .title s => Named m s
  | .descriptor f => Inspected m f
  | .steps rs => Original m ∧ ∃ t, Advanced q (begin (project m) m.id) rs t
  | .spread ys xs => Spread q m ys xs

theorem tried {q m z} (ok : trial q m z = some true) : Tried q m z := by
  cases z with
  | has b => exact membership (Option.some.inj ok)
  | method => exact original_method ok
  | title s => exact title_at (Option.some.inj ok)
  | descriptor f => exact inspected ok
  | steps rs =>
    rw [trial] at ok
    obtain ⟨w,a,r⟩ := unpack ok
    obtain ⟨found,rfl⟩ := began a
    obtain ⟨_,k,_⟩ := unpack r
    exact ⟨found,_,advanced k⟩
  | spread => exact spread_checked ok

def invoke (q : Actuals) (body : Body) : Option Bool := do
  let m ← init q
  let t ← actions m body.before
  trial q t body.query

def Invoked (q : Actuals) (body : Body) :=
  ∃ m t, init q = some m ∧ Acted m body.before t ∧ Tried q t body.query

theorem invoked {q body} (ok : invoke q body = some true) : Invoked q body := by
  unfold invoke at ok
  obtain ⟨_,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  exact ⟨_,_,a,acted b,tried r⟩

end JsProof.Test262.ArgumentIteratorFrames
