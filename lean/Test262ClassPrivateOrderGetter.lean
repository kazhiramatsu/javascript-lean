import Test262ClassPrivateOrderAdopt

/-!
Object pattern evaluation. The source is allocated before forming
the LHS reference. An ordinary accessor Get receives that source,
while the arrow inside the getter captures the outer receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

structure Source where
  holder : ObjectId
  getter : ObjectId
  heap : World

def prop (fn : ObjectId) : Object :=
  {properties := [(key "a",.accessor (some fn) none true true)]}

def accessor (h : World) : Source :=
  let (fn,u) := h.allocate {}
  let (id,t) := u.allocate (prop fn)
  ⟨id,fn,t⟩

def Source.read (s : Source) (call : Objects.Calls Memory) : Extract := fun h =>
  get call h s.holder (key "a") (.object s.holder) h.nodes.length

def Source.result (s : Source) (call : Objects.Calls Memory) :=
  call s.getter (.object s.holder) [] s.heap

def dispatch (subject : Subject) (address : Option Address) : Objects.Calls Memory :=
  fun _ _ _ h =>
    match subject,address with
    | .poison,_ => (Classes.throwHarness h []).map Objects.Value.primitive
    | .stamp v,some a =>
      match adopt v h a with
      | some t => (.normal (.primitive (.text v)),t)
      | none => (.throwValue .undef,h)
    | _,_ => (.throwValue .undef,h)

def extracted (subject : Subject) (address : Option Address) (h : World) :=
  let src := accessor h
  assign address (src.read (dispatch subject address)) src.heap

def Extracted (subject : Subject) (address : Option Address) (h : World) (out : Outcome Memory V) :=
  let src := accessor h
  Assigned address (src.read (dispatch subject address)) src.heap out

variable {h t : World} {address : Option Address} {a : Address} {subject : Subject}
  {out : Outcome Memory V} {v : Text}

theorem extracted_iff : extracted subject address h = some out ↔ Extracted subject address h out :=
  assign_iff

theorem getter_get (h : World) (call : Objects.Calls Memory) :
    let s := accessor h
    Get call s.heap s.holder (key "a") (.object s.holder) s.heap.nodes.length (s.result call) := by
  let after := (h.allocate {}).2
  let obj := prop h.nodes.length
  have node := after.node_allocate obj
  have own : obj.own (key "a") = some (.accessor (some h.nodes.length) none true true) := rfl
  have size : (accessor h).heap.nodes.length = after.nodes.length + 1 := by
    change (after.nodes ++ [obj]).length = _
    rw [List.length_append]; rfl
  dsimp only
  rw [size]
  exact ⟨_,.own node own,.getter⟩

theorem preempts_every_getter (h : World) (call : Objects.Calls Memory) :
    let src := accessor h
    assign none (src.read call) src.heap = some (.throwValue (.object src.heap.nodes.length),
      (src.heap.allocate (Classes.errorInstance 1 [])).2) := uninitialized _ _

theorem getter_before_missing (a : Address) (h : World) :
    ∃ err t, Classes.throwHarness (accessor h).heap [] = (.throwValue err,t) ∧
      extracted .poison (some a) h = some (.throwValue err,t) ∧
      (∀ b, Classes.findSlot t b = Classes.findSlot h b) := by
  obtain ⟨_,_,_,_,_,_,failed,_,_,_,_,same⟩ := Classes.throw_fresh (accessor h).heap []
  refine ⟨_,_,failed,getter_error ?_ _,same⟩
  have read := get_iff.mp (getter_get h (dispatch .poison (some a)))
  unfold Source.result dispatch at read
  dsimp only at read
  rw [failed] at read
  exact read

theorem getter_installs (made : Adopted v (accessor h).heap a t)
    (absent : Classes.findSlot h a = none) :
    let result := Classes.putSlot t a (.field (.text v))
    write (accessor h).heap a (.primitive (.text v)) = some (.typeError,(accessor h).heap) ∧
    extracted (.stamp v) (some a) h = some (.normal (.primitive (.text v)),result) ∧
    CompoundPrivate.read result a = some (.normal (.primitive (.text v)),result) := by
  have read := get_iff.mp (getter_get h (dispatch (.stamp v) (some a)))
  unfold Source.result dispatch at read
  dsimp only at read
  rw [adopt_iff.mpr made] at read
  have lhs : (accessor h).read (dispatch (.stamp v) (some a)) (accessor h).heap =
      some (.normal (.primitive (.text v)),t) := read
  have same : Classes.findSlot (accessor h).heap a = none := absent
  exact ⟨missing same _,(newly_present lhs same made.branded.1).2,
    (stamped lhs made.branded.1).2.1⟩

theorem stamp_witness {ret : V} (absent : Classes.findSlot h a = none)
    (ok : Extracted (.stamp v) (some a) h (.normal ret,t)) :
    ∃ u, Adopted v (accessor h).heap a u ∧ ret = .primitive (.text v) ∧
      t = Classes.putSlot u a (.field (.text v)) ∧
      CompoundPrivate.read t a = some (.normal ret,t) := by
  have normal := Objects.Assignment.normal_iff.mp ok
  obtain ⟨_,_,_,left,right,_⟩ := normal
  cases left
  change (accessor h).read (dispatch (.stamp v) (some a)) (accessor h).heap = _ at right
  have same := Option.some.inj
    ((get_iff.mp (getter_get h (dispatch (.stamp v) (some a)))).symm.trans right)
  unfold Source.result dispatch at same
  dsimp only at same
  cases made : adopt v (accessor h).heap a with
  | none => rw [made] at same; cases same
  | some u =>
    have adopts := adopt_iff.mp made
    have effects := getter_installs adopts absent
    cases Option.some.inj (effects.2.1.symm.trans (extracted_iff.mpr ok))
    exact ⟨_,adopts,rfl,rfl,effects.2.2⟩
end JsProof.Test262.ClassPrivateOrder
