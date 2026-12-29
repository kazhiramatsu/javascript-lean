import Test262ArrayCoercionCalls

/-!
For borrowed methods the optional indexed assignment precedes the new
object and length Set. One-object Array construction stores the object
as its only element. The empty separator check still allocates an Array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

structure Launch where
  heap : Memory
  id : Nat
  goal : Goal

def first (h : Memory) : Site → Option Memory
  | .length _ (some d) => set h src (indexKey 0) (.primitive d)
  | _ => some h

def First (h : Memory) (s : Site) (t : Memory) : Prop :=
  match s with
  | .length _ (some d) => Set inert h src (indexKey 0) (.primitive d) (.object src)
      h.nodes.length (.normal true,t)
  | _ => t = h

theorem prepared {h t : Memory} {site : Site} (ok : first h site = some t) :
    First h site t := by
  cases site with
  | length _ d =>
    cases d with
    | some => exact set_rule ok
    | none => cases ok;rfl
  | _ => cases ok;rfl

def Op.goal : Op → Goal
  | .join => .join .undef
  | .ends m => .ends m

def build (h : Memory) (i : Nat) : Site → Option Launch
  | .length m _ => do
    let u ← set h src lengthKey (.object i)
    return ⟨u,src,m.goal⟩
  | .separator false => some ⟨h,src,.join (.object i)⟩
  | .separator true => do
    let a ← Arrays.literal (some arrayProto) []
    let (j,t) := h.allocate a
    return ⟨t,j,.join (.object i)⟩
  | .item useText => do
    let a ← arrayObject [.object i]
    let (j,t) := h.allocate a
    return ⟨t,j,if useText then .text else .join .undef⟩

inductive Built (h : Memory) (i : Nat) : Site → Launch → Prop where
  | length : Set inert h src lengthKey (.object i) (.object src) h.nodes.length (.normal true,t) →
      Built h i (.length m d) ⟨t,src,m.goal⟩
  | existing : Built h i (.separator false) ⟨h,src,.join (.object i)⟩
  | empty : Arrays.literal (some arrayProto) [] = some o → h.allocate o = (j,t) →
      Built h i (.separator true) ⟨t,j,.join (.object i)⟩
  | single : Arrays.Constructs (some arrayProto) [.object i] (some o) → h.allocate o = (j,t) →
      Built h i (.item b) ⟨t,j,if b then .text else .join .undef⟩

theorem built {h : Memory} {i : Nat} {site : Site} {a : Launch}
    (ok : build h i site = some a) : Built h i site a := by
  cases site with
  | length =>
    obtain ⟨_,put,e⟩ := unpack ok
    cases e
    exact .length (set_rule put)
  | separator b =>
    cases b with
    | false => cases ok;exact .existing
    | true =>
      obtain ⟨o,init,e⟩ := unpack ok
      cases e
      exact .empty init rfl
  | item =>
    obtain ⟨o,init,e⟩ := unpack ok
    cases e
    exact .single (Arrays.construct_iff.mp init) rfl

def prepare (h : Memory) (t : Trial) : Option Launch := do
  let u ← first h t.site
  let (i,v) := make u t.object
  build v i t.site

def Ready (h : Memory) (t : Trial) (a : Launch) :=
  ∃ u, First h t.site u ∧ Built (make u t.object).2 (make u t.object).1 t.site a

theorem ready {h : Memory} {t : Trial} {a : Launch}
    (ok : prepare h t = some a) : Ready h t a := by
  obtain ⟨_,init,launch⟩ := unpack ok
  exact ⟨_,prepared init,built launch⟩
end JsProof.Test262.ArrayCoercion
