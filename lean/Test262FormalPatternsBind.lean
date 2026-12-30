import Test262FormalPatternsChoice
import ObjectGlobalFunction

/-!
Create an ordinary function and its prototype on the growing heap, then bind it through the full global operation. Existing unrelated data descriptors and allocated objects survive each new declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

open TopLevel (varProperty)

def root := 4
def start := (FunctionNew.start.allocate {prototype:=some 0}).2

def install (o : Object) (k : Key) (f : ObjectId) :=
  let a := o.put k (varProperty (.object f))
  a.put k (varProperty (.object f))

def bound (h : Store) (o : Object) (k : Key) (f : ObjectId) :=
  (h.setNode root (o.put k (varProperty (.object f)))).setNode root (install o k f)

variable {o : Object} {h : Store} {k : Key} {i : Nat}

theorem separated (o : Object) (k : Key) (f : Nat) (ne : other ≠ k) :
    (install o k f).own other = o.own other :=
  (Object.own_put_other _ ne _).trans (Object.own_put_other o ne _)

theorem bind_here (known : h.node root = some o) (k : Key) (f : ObjectId) :
    (bound h o k f).node root = some (install o k f) :=
  Heap.node_setNode (Heap.node_setNode known _) _

theorem bind_other (h : Store) (o : Object) (k : Key) (f : ObjectId) (ne : i ≠ root) :
    (bound h o k f).node i = h.node i :=
  (Heap.node_setNode_other _ ne _).trans (Heap.node_setNode_other h ne _)

theorem placed (known : h.node root = some o)
    (openSlot : o.extensible = true) (free : o.own k = none) (f : ObjectId) :
    GlobalVar.FunctionBound root deny h k f (bound h o k f) := by
  let d := varProperty (.object f)
  let a := o.put k d
  have put : JsProof.Objects.Properties.define o k (.full d) = some a := by
    rw [Objects.Properties.define,free,openSlot]
    change some (Objects.Properties.install o k d) = some a
    rw [Objects.Properties.install,free]
    rfl
  refine ⟨o,a,known,free,openSlot,Objects.Properties.define_iff.mp put,?_⟩
  intro strict
  apply GlobalVar.assigned
  have live := Heap.node_setNode known a
  have ok : guard (f:=Option) (a.own k = some d) = some () := by
    unfold guard;rw [ite_eq_left (Object.own_put ..)];rfl
  exact repack live (repack ok rfl)

def subsequent (h : Store) (x : String) (p : Params) :=
  (FunctionNew.ordinary h x p.count).2

def Step (h : Store) (o : Object) (x : String) (p : Params) (t : Store) (w : Object) :=
  let i := h.nodes.length
  let s := subsequent h x p
  h.node i = none ∧ h.node (i+1) = none ∧
  s.node i = some (FunctionNew.ordinaryPrototype (i+1)) ∧
  s.node (i+1) = some (FunctionNew.ordinaryFunction x p.count i) ∧
  GlobalVar.FunctionBound root deny s (key x) (i+1) t ∧
  w = install o (key x) (i+1) ∧ t.node root = some w

def Remain (h : Store) (o : Object) (t : Store) (w : Object) :=
  (∀ i v, i ≠ root → h.node i = some v → t.node i = some v) ∧
  (∀ k d, o.own k = some d → w.own k = some d)

def Saved (h : Store) (o : Object) (x : String) (p : Params) :=
  ∃ i, i ≠ root ∧ i+1 ≠ root ∧
    h.node i = some (FunctionNew.ordinaryPrototype (i+1)) ∧
    h.node (i+1) = some (FunctionNew.ordinaryFunction x p.count i) ∧
    o.own (key x) = some (varProperty (.object (i+1)))

theorem save {x : String} (live : h.node root = some o) (openSlot : o.extensible = true)
    (free : o.own (key x) = none) (p : Params) :
    let f := h.nodes.length+1
    let t := bound (subsequent h x p) o (key x) f
    let w := install o (key x) f
    Step h o x p t w ∧ Remain h o t w ∧ Saved t w x p := by
  have fresh := Heap.node_lt live
  have ne := Nat.ne_of_gt fresh
  have later := Nat.ne_of_gt (Nat.lt_succ_of_lt fresh)
  let s := subsequent h x p
  let f := h.nodes.length+1
  let t := bound s o (key x) f
  have first := FunctionNew.pair h x p.count
  dsimp only [FunctionNew.ordinary] at first
  obtain ⟨pos,no1,no2,a,b,keep,_⟩ := first
  rw [pos] at no2 a b
  have current := keep _ _ live
  refine ⟨⟨no1,no2,a,b,placed current openSlot free f,rfl,bind_here current _ _⟩,
    ⟨?_,?_⟩,h.nodes.length,ne,later,?_,?_,Object.own_put ..⟩
  · intro j u hn before
    exact (bind_other s o (key x) f hn).trans (keep j u before)
  · intro k d old
    have other : k ≠ key x := by
      intro eq;subst k;rw [free] at old;cases old
    exact (separated o _ f other).trans old
  · exact (bind_other s o (key x) f ne).trans a
  exact (bind_other s o (key x) f later).trans b

end JsProof.Test262.FormalPatterns
