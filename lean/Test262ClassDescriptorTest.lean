import Test262ClassDescriptorSnapshot

/-!
Every assertion in the local function reads from the previously allocated
descriptor object. typeof checks positive method identities against the
closure registry. The in operator performs a full prototype search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def dataOnly : Calls State := fun _ _ _ h => (.typeError,h)

def read (h : World) (j : ObjectId) (k : Part) : Option V := do
  let (v,_) ← normal (Objects.get dataOnly h j k.key (.object j) h.nodes.length)
  return v

def ReadField (h : World) (j : ObjectId) (k : Part) (v : V) :=
  Get dataOnly h j k.key (.object j) h.nodes.length (.normal v,h)

def Test.observe (s : Scope) (h : World) (j : ObjectId) : Test → Option Unit
  | .exact part expected => do
    let v ← read h j part
    guard (decide (v = .primitive expected))
  | .kind part expected => do
    let .object id ← read h j part | none
    let _ ← s.resolve id
    guard (decide (str "function" = .primitive (.text expected)))
  | .prototype part expected => do
    let .object id ← read h j part | none
    let hit ← search h id (key "prototype") h.nodes.length
    guard (decide (hit.isSome = expected))

def Observed (s : Scope) (h : World) (j : ObjectId) : Test → Prop
  | .exact part expected => ReadField h j part (.primitive expected)
  | .kind part expected =>
    ∃ id fn, ReadField h j part (.object id) ∧ s.resolve id = some fn ∧
      str "function" = .primitive (.text expected)
  | .prototype part expected =>
    ∃ id hit, ReadField h j part (.object id) ∧
      Search h id (key "prototype") h.nodes.length hit ∧ hit.isSome = expected

def check (s : Scope) (h : World) (j : ObjectId) : List Test → Option Unit
  | [] => some ()
  | x::xs => do x.observe s h j; check s h j xs

inductive Checked (s : Scope) (h : World) (j : ObjectId) : List Test → Prop where
  | nil : Checked s h j []
  | cons : Observed s h j x → Checked s h j xs → Checked s h j (x::xs)

variable {s : Scope} {h : World} {j : ObjectId} {k : Part} {v : V} {x : Test} {xs : List Test}

theorem read_iff : read h j k = some v ↔ ReadField h j k v := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,got,done⟩ := unpack ok
    cases done
    have g := get_iff.mpr (normal_iff.mp got)
    obtain ⟨path,search,body⟩ := g
    refine ⟨path,search,?_⟩
    generalize path.map Found.descriptor = d at body ⊢
    cases body <;> constructor
  · intro got
    exact repack (normal_iff.mpr (get_iff.mp got)) rfl

theorem observe_iff : x.observe s h j = some () ↔ Observed s h j x := by
  cases x with
  | exact part value =>
    constructor
    · intro ok
      obtain ⟨_,got,test⟩ := unpack ok
      cases of_decide_eq_true (guarded test)
      exact read_iff.mp got
    · intro read
      exact repack (read_iff.mpr read) (by rw [decide_eq_true rfl];rfl)
  | kind part expected =>
    constructor
    · intro ok
      obtain ⟨x,got,ok⟩ := unpack ok
      cases x with
      | object id =>
        obtain ⟨_,found,test⟩ := unpack ok
        exact ⟨_,_,read_iff.mp got,found,of_decide_eq_true (guarded test)⟩
      | _ => cases ok
    · rintro ⟨_,_,got,found,same⟩
      exact repack (read_iff.mpr got) (repack found (by rw [decide_eq_true same];rfl))
  | prototype part expected =>
    constructor
    · intro ok
      obtain ⟨x,got,ok⟩ := unpack ok
      cases x with
      | object id =>
        obtain ⟨_,found,test⟩ := unpack ok
        exact ⟨_,_,read_iff.mp got,search_iff.mpr found,of_decide_eq_true (guarded test)⟩
      | _ => cases ok
    · rintro ⟨_,_,got,found,same⟩
      exact repack (read_iff.mpr got) (repack (search_iff.mp found)
        (by rw [decide_eq_true same];rfl))

theorem checked_iff : check s h j xs = some () ↔ Checked s h j xs := by
  constructor
  · intro ok
    induction xs with
    | nil => exact .nil
    | cons _ _ ih =>
      obtain ⟨u,first,rest⟩ := unpack ok
      cases u
      exact .cons (observe_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => exact repack (observe_iff.mpr first) ih
end JsProof.Test262.ClassDescriptor
