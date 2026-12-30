import Test262IntlArrayInvokeCall
import ObjectIdentityCompare

/-!
Three loops in source order. Each body creates its singleton and the spy additionally allocates a method, a receiver and a rest parameter array. Earlier tables and sentinel identity survive the entire trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayInvoke
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V ascii str)
open Iteration
open ArrayLocaleElements.Args (Collected sentinel labelKey)
open ArrayJoin.Dense (array)
def Preserves (h u : Store) := ∀ {i o}, h.node i = some o → u.node i = some o
def functionHeap (h : Store) := (h.allocate {}).2
def spyHeap (h : Store) := ((functionHeap h).allocate (method h.nodes.length)).2
def spyVal (h : Store) : V := .object (functionHeap h).nodes.length
def prepared (h : Store) := wrap (spyHeap h) (spyVal h)

def Matches (received expected : List V) : Prop :=
  ∃ x y a b, received = [x,y] ∧ expected = [a,b] ∧
    Identity.same x a = true ∧ Identity.same y b = true

structure Checked (h : Store) (r : Row) : Prop where
  fresh : (prepared h).node (prepared h).nodes.length = none
  methodFound : (prepared h).node (functionHeap h).nodes.length = some (method h.nodes.length)
  wrapper : (prepared h).node (spyHeap h).nodes.length = some (array id [spyVal h])
  invoked : Invocation.Invoked (observer (functionHeap h).nodes.length h.nodes.length r.claim)
    (prepared h) (spyVal h) labelKey r.forwarded (.normal (str "ok"),rest (prepared h) r.forwarded)
  spread : Collected (rest (prepared h) r.forwarded) (prepared h).nodes.length r.forwarded
  matched : Matches r.forwarded r.claim
  reply : Seen (spyVal h) (spyHeap h).nodes.length (functionHeap h).nodes.length
    h.nodes.length r.claim r.forwarded (prepared h) (rest (prepared h) r.forwarded) (ascii "ok")

theorem check (h : Store) {r : Row} (ok : agrees r = true) : Checked h r := by
  have found : (prepared h).node (functionHeap h).nodes.length = some (method h.nodes.length) :=
    Heap.allocate_preserves (Heap.node_allocate _ _) _
  have eq := (aligned ok).symm
  refine ⟨Heap.allocate_fresh _ {},found,Heap.node_allocate _ _,called found eq,
    Indexed.Literal.dense _ (Heap.node_allocate _ _) (show 2 ≤ Arrays.maxLength by decide),?_,
    returned _ found eq⟩
  rw [← eq]
  exact ⟨_,_,_,_,rfl,rfl,(Identity.same_iff _ _).mpr rfl,(Identity.same_iff _ _).mpr rfl⟩

inductive Phase where
  | undef | null | callback

inductive Visit (h : Store) (r : Row) : Phase → Store → Prop where
  | skipped : Seen .undef h.nodes.length 0 0 r.claim r.forwarded
      (wrap h .undef) (wrap h .undef) [] → Visit h r .undef (wrap h .undef)
  | skippedNull : Seen (.primitive .null) h.nodes.length 0 0 r.claim r.forwarded
      (wrap h (.primitive .null)) (wrap h (.primitive .null)) [] →
      Visit h r .null (wrap h (.primitive .null))
  | callback : Checked h r → Visit h r .callback (rest (prepared h) r.forwarded)

theorem visit (h : Store) {r : Row} (ok : agrees r = true) (mode : Phase) :
    ∃ t, Visit h r mode t ∧ Preserves h t := by
  cases mode with
  | undef => exact ⟨_,.skipped (observed rfl (Nat.zero_le _)),fun hit => Heap.allocate_preserves hit _⟩
  | null => exact ⟨_,.skippedNull (observed rfl (Nat.zero_le _)),fun hit => Heap.allocate_preserves hit _⟩
  | callback =>
    refine ⟨_,.callback (check h ok),?_⟩
    intro i o hit
    exact Heap.allocate_preserves (Heap.allocate_preserves
      (Heap.allocate_preserves (Heap.allocate_preserves hit _) _) _) _

inductive Loop (mode : Phase) : Store → List Row → Store → Prop where
  | done : Loop mode h [] h
  | more : Visit h r mode t → Loop mode t rs u → Loop mode h (r::rs) u

theorem loop (h : Store) {rs : List Row} (ok : bounded rs = true) (mode : Phase) :
    ∃ t, Loop mode h rs t ∧ Preserves h t := by
  induction rs generalizing h with
  | nil => exact ⟨_,.done,fun hit => hit⟩
  | cons r rs ih =>
    rw [bounded,Bool.and_eq_true,Bool.and_eq_true] at ok
    obtain ⟨u,ran,here⟩ := visit h ok.1.2 mode
    obtain ⟨t,tail,after⟩ := ih u ok.2
    exact ⟨t,.more ran tail, fun hit => after (here hit)⟩

def verify (p : Program) := decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) && bounded p.rows

structure Passed (p : Program) : Prop where
  reached : 0 < p.rows.length
  tableIterated : Collected (table p.rows) 4 (references 5 p.rows)
  contents : Entries (table p.rows) 5 p.rows
  runs : ∃ t u v, Loop .undef (table p.rows) p.rows t ∧ Loop .null t p.rows u ∧
    Loop .callback u p.rows v ∧ Preserves (table p.rows) v ∧ v.node 2 = some sentinel

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨t,a,pa⟩ := loop (table p.rows) ok.2 .undef
  obtain ⟨u,b,pb⟩ := loop t ok.2 .null
  obtain ⟨v,c,pc⟩ := loop u ok.2 .callback
  refine ⟨ok.1.1,Indexed.Literal.dense _ rfl ?_,installed ok.2 (base p.rows) rfl,
    t,u,v,a,b,c,fun hit => pc (pb (pa hit)),pc (pb (pa rfl))⟩
  rw [references_length]
  exact ok.1.2
end JsProof.Test262.IntlArrayInvoke
