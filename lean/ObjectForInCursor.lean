import ObjectKeys
import ObjectBounds

/-!
ECMA-262 2025 §§14.7.5.9–10. One internal step of the ordinary
For-In Iterator. A cursor with todo = none has not visited this
object. A present list, even the empty one, comes from the first
OwnPropertyKeys call on this owner. Descriptor checks and parent
selection always refer to the current heap. The seen list is stored
in reverse order because only membership is observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)

def strings : List Key → List Text
  | [] => []
  | .symbol _ :: xs => strings xs
  | .string name :: xs => name :: strings xs

theorem strings_iff {k : Text} {xs : List Key} :
    k ∈ strings xs ↔ Key.string k ∈ xs := by
  induction xs with
  | nil => constructor <;> intro p <;> cases p
  | cons x xs ih =>
    cases x with
    | symbol id =>
      rw [strings,List.mem_cons,ih]
      exact ⟨.inr,fun h => h.resolve_left (by intro h; cases h)⟩
    | string v =>
      rw [strings,List.mem_cons,List.mem_cons,ih]
      exact ⟨fun h => h.imp_left (congrArg Key.string),fun h => h.imp_left Key.string.inj⟩

def names (o : Object) : List Text := strings o.ownKeys

theorem names_iff (o : Object) (k : Text) :
    k ∈ names o ↔ (o.own (.string k)).isSome = true :=
  strings_iff.trans (o.mem_ownKeys _)

structure Cursor where
  base : Option ObjectId
  seen : List Text := []
  todo : Option (List Text) := none
  deriving DecidableEq

def start (id : ObjectId) : Cursor := {base := some id}

def Cursor.keys (c : Cursor) (o : Object) : List Text :=
  match c.todo with
  | none => names o
  | some ks => ks

def Cursor.up (c : Cursor) (o : Object) : Cursor :=
  {base := o.prototype,seen := c.seen}

def Cursor.pending (c : Cursor) (ks : List Text) : Cursor := {c with todo := some ks}

def Cursor.mark (c : Cursor) (k : Text) (ks : List Text) : Cursor :=
  {c with seen := k :: c.seen,todo := some ks}

inductive Progress where
  | done
  | skip (next : Cursor)
  | emit (key : Text) (next : Cursor)
  deriving DecidableEq

def recorded (k : Text) : List Text → Bool
  | [] => false
  | x :: xs => if k = x then true else recorded k xs

theorem recorded_iff {k : Text} {xs : List Text} : recorded k xs = true ↔ k ∈ xs := by
  induction xs with
  | nil => constructor <;> intro p <;> cases p
  | cons x xs ih =>
    rw [recorded,List.mem_cons]
    by_cases eq : k = x
    · rw [ite_eq_left eq]; exact ⟨fun _ => .inl eq,fun _ => rfl⟩
    · rw [ite_eq_right eq,ih]
      exact ⟨.inr,fun h => h.resolve_left eq⟩

def choose (c : Cursor) (o : Object) : List Text → Progress
  | [] => .skip (c.up o)
  | k :: ks =>
    if recorded k c.seen then .skip (c.pending ks) else
    match o.own (.string k) with
    | none => .skip (c.pending ks)
    | some d =>
      if d.enumerable then .emit k (c.mark k ks) else .skip (c.mark k ks)

variable {S : Type}

def step (h : Heap S) (c : Cursor) : Option Progress :=
  match c.base with
  | none => some .done
  | some id => (h.node id).map (fun o => choose c o (c.keys o))

inductive Step (h : Heap S) (c : Cursor) : Progress → Prop where
  | stop : c.base = none → Step h c .done
  | parent : c.base = some i → h.node i = some o → c.keys o = [] →
      Step h c (.skip (c.up o))
  | visited : c.base = some i → h.node i = some o → c.keys o = k::ks →
      k ∈ c.seen → Step h c (.skip (c.pending ks))
  | removed : c.base = some i → h.node i = some o → c.keys o = k::ks →
      k ∉ c.seen → o.own (.string k) = none → Step h c (.skip (c.pending ks))
  | hidden : c.base = some i → h.node i = some o → c.keys o = k::ks →
      k ∉ c.seen → o.own (.string k) = some d → d.enumerable = false →
      Step h c (.skip (c.mark k ks))
  | visible : c.base = some i → h.node i = some o → c.keys o = k::ks →
      k ∉ c.seen → o.own (.string k) = some d → d.enumerable = true →
      Step h c (.emit k (c.mark k ks))

variable {h : Heap S} {c : Cursor} {a b : Progress}

theorem step_ready {i o} (id : c.base = some i) (node : h.node i = some o) :
    step h c = some (choose c o (c.keys o)) := by
  rw [step,id]
  change Option.map (fun v => choose c v (c.keys v)) (h.node i) = _
  rw [node]
  rfl

theorem Step.run (s : Step h c a) : step h c = some a := by
  cases s with
  | stop endOf => rw [step,endOf]
  | parent id node empty => rw [step_ready id node,empty,choose]
  | visited id node keys seen =>
    rw [step_ready id node,keys,choose,ite_eq_left (recorded_iff.mpr seen)]
  | removed id node keys fresh gone =>
    rw [step_ready id node,keys,choose,ite_eq_right (fun yes => fresh (recorded_iff.mp yes)),gone]
  | hidden id node keys fresh desc hidden =>
    rw [step_ready id node,keys,choose,ite_eq_right (fun yes => fresh (recorded_iff.mp yes)),desc]; dsimp only; rw [hidden]; rfl
  | visible id node keys fresh desc visible =>
    rw [step_ready id node,keys,choose,ite_eq_right (fun yes => fresh (recorded_iff.mp yes)),desc]; dsimp only; rw [visible]; rfl

theorem step_iff : step h c = some a ↔ Step h c a := by
  refine ⟨fun eq => ?_, Step.run⟩
  rw [step] at eq
  cases base : c.base with
  | none => rw [base] at eq; cases eq; exact .stop base
  | some id =>
    rw [base] at eq
    change Option.map (fun v => choose c v (c.keys v)) (h.node id) = _ at eq
    cases node : h.node id with
    | none => rw [node] at eq; cases eq
    | some o =>
      rw [node,Option.map_some] at eq
      cases keys : c.keys o with
      | nil =>
        rw [keys,choose] at eq
        cases eq
        exact .parent base node keys
      | cons k ks =>
        rw [keys,choose] at eq
        by_cases found : recorded k c.seen = true
        · rw [ite_eq_left found] at eq
          cases eq
          exact .visited base node keys (recorded_iff.mp found)
        rw [ite_eq_right found] at eq
        have seen : k ∉ c.seen := fun mem => found (recorded_iff.mpr mem)
        cases own : o.own (.string k) with
        | none => rw [own] at eq; cases eq; exact .removed base node keys seen own
        | some d =>
          rw [own] at eq
          dsimp only at eq
          cases attr : d.enumerable with
          | false => rw [attr] at eq; cases eq; exact .hidden base node keys seen own attr
          | true => rw [attr] at eq; cases eq; exact .visible base node keys seen own attr

theorem Step.deterministic (x : Step h c a) (y : Step h c b) : a = b :=
  Option.some.inj (x.run.symm.trans y.run)

theorem snapshot (c : Cursor) (ks : List Text) (o p : Object) :
    (c.pending ks).keys o = (c.pending ks).keys p ∧ (c.pending ks).keys p = ks :=
  ⟨rfl,rfl⟩

end JsProof.Objects.ForIn
