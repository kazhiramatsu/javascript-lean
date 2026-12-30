import ObjectIntlOptions
import ObjectArrayCreate

/-!
ECMA-262 §13.3.5.1.1 EvaluateNew. Read the member, evaluate the
arguments, then test IsConstructor. Absence from a projected namespace
is an explicit premise. Nothing here constrains optional host additions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Missing
structure Context where
  global : ObjectId
  root : ObjectId
  proto : ObjectId
  fuel : Nat

def name := Options.field "Segment"
def parent := Options.field "Intl"
def empty (c : Context) := Arrays.build (some c.proto) 0 []
variable {S A : Type} {h : Heap S} {c : Context}

/-- Only the two properties observed by the expression are constrained. -/
structure Absent (c : Context) (h : Heap S) : Prop where
  namespaceFound : ∃ owner w e a, Search h c.global parent c.fuel
    (some ⟨owner,.data (.object c.root) w e a⟩)
  missing : Search h c.root name c.fuel none

def evaluate (c : Context) (call : Calls S) (capable : Heap S → ObjectId → Bool)
    (construct : ObjectId → List Value → Heap S → Option (Outcome S A))
    (h : Heap S) (x : Value) : Option (Outcome S A) := do
  let home ← get call h c.global parent (.object c.global) c.fuel
  home.bind fun base t => do
    let .object root := base | none
    let target ← get call t root name base c.fuel
    target.bind fun ctor u =>
      let (id,v) := u.allocate (empty c)
      match ctor with
      | .object f =>
        if capable v f then construct f [.object id,x] v else some (.typeError,v)
      | _ => some (.typeError,v)

theorem preserve {i k fuel hit} (s : Search h i k fuel hit) (o : Object) :
    Search (h.allocate o).2 i k fuel hit := by
  induction s with
  | own node key => exact .own (Heap.allocate_preserves node o) key
  | missing node key last => exact .missing (Heap.allocate_preserves node o) key last
  | parent node key next _ ih => exact .parent (Heap.allocate_preserves node o) key next ih

theorem Absent.after (a : Absent c h) (o : Object) : Absent c (h.allocate o).2 := by
  obtain ⟨owner,w,e,b,hit⟩ := a.namespaceFound
  exact ⟨⟨owner,w,e,b,preserve hit o⟩,preserve a.missing o⟩

theorem Absent.no_body (a : Absent c h) (call : Calls S) (capable)
    (construct : ObjectId → List Value → Heap S → Option (Outcome S A)) (x : Value) :
    evaluate c call capable construct h x = some (.typeError,(h.allocate (empty c)).2) := by
  obtain ⟨owner,w,e,b,hit⟩ := a.namespaceFound
  have global : Get call h c.global parent (.object c.global) c.fuel (.normal (.object c.root),h) :=
    ⟨_,hit,.data⟩
  have missing : Get call h c.root name (.object c.root) c.fuel (.normal .undef,h) :=
    ⟨_,a.missing,.absent⟩
  rw [evaluate,get_iff.mp global]
  change (do
    let target ← get call h c.root name (.object c.root) c.fuel
    target.bind fun ctor u =>
      let (id,v) := u.allocate (empty c)
      match ctor with
      | .object f => if capable v f then construct f [.object id,x] v else some (.typeError,v)
      | _ => some (.typeError,v)) = _
  rw [get_iff.mp missing]
  rfl

inductive All (c : Context) : Heap S → List Value → Prop where
  | done : All c t []
  | step : Absent c t → Arrays.literal (some c.proto) [] = some (empty c) →
      t.node t.nodes.length = none →
      (∀ (A : Type) (call : Calls S) (capable) (body : ObjectId → List Value → Heap S → Option (Outcome S A)),
        evaluate c call capable body t x = some (.typeError,(t.allocate (empty c)).2)) →
      All c (t.allocate (empty c)).2 tail → All c t (x::tail)

theorem failed (a : Absent c h) (xs : List Value) : All c h xs := by
  induction xs generalizing h with
  | nil => exact .done
  | cons v vs ih =>
    exact .step a rfl (h.allocate_fresh (empty c)) (fun _ call f g => a.no_body call f g v)
      (ih (a.after _))

end JsProof.Objects.Intl.Missing
