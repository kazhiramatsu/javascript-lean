import FlowPrivate
import FlowRules

/-! Local rules for the hidden store. Private updates leave all ordinary
property queries unchanged, even for a matching public spelling. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand
open Objects (Object)

variable {sys : Machine} {s t : World} {o : Object} {a b : Address} {h : Heap}
  {x v : Val} {slot old : Slot} {g f : Nat} {other : Option Nat} {out : Reply}

theorem find_put (h : Heap) (a : Address) (slot : Slot) :
    find (put h a slot) a = some slot := by
  simp only [find,put,lookup,ite_true]

theorem find_other (ne : a ≠ b) (h : Heap) (slot : Slot) :
    find (put h b slot) a = find h a := by
  simp only [find,put,lookup,ite_eq_right ne]

theorem different_class {receiver id j : Nat} (ne : id ≠ j) (h : Heap) (x : String) (slot : Slot) :
    find (put h ⟨receiver,j,x⟩ slot) ⟨receiver,id,x⟩ = find h ⟨receiver,id,x⟩ :=
  find_other (fun eq => ne (congrArg Address.owner eq)) h slot

theorem different_receiver {i j id : Nat} (ne : i ≠ j) (h : Heap) (x : String) (slot : Slot) :
    find (put h ⟨j,id,x⟩ slot) ⟨i,id,x⟩ = find h ⟨i,id,x⟩ :=
  find_other (fun eq => ne (congrArg Address.receiver eq)) h slot

theorem unaffected (h : Heap) (a : Address) (nodes : List Object) :
    find {h with nodes} a = find h a := rfl

theorem not_property (h : Heap) (a : Address) (slot : Slot) (i : Nat) (k : Key) (n : Nat) :
    Objects.search (put h a slot) i k n = Objects.search h i k n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have atId : (put h a slot).node i = h.node i := rfl
    rw [Objects.search,Objects.search,atId]
    cases h.node i with
    | none => rfl
    | some obj =>
      dsimp only
      cases obj.own k with
      | some => rfl
      | none =>
        dsimp only
        cases obj.prototype with
        | none => rfl
        | some j => exact ih j

theorem inspect_iff {α : Type} {k : World → Option Slot → Action α} {r : Exit α}
    (live : s.heap.node a.receiver = some o) :
    Runs sys (inspect a k) s r t ↔ Runs sys (k s (find s.heap a)) s r t := by
  rw [inspect,Runs.read_iff,live]

theorem insert_iff {r : Exit Unit} (live : s.heap.node a.receiver = some o)
    (absent : find s.heap a = none) :
    Runs sys (install a slot) s r t ↔ .ok () = r ∧ {s with heap := put s.heap a slot} = t := by
  rw [install,inspect_iff live,absent]
  exact Runs.write_iff.trans Runs.done_iff

theorem duplicate_iff {r : Exit Unit} (live : s.heap.node a.receiver = some o)
    (present : find s.heap a = some old) :
    Runs sys (install a slot) s r t ↔ .error .typeError = r ∧ s = t := by
  rw [install,inspect_iff live,present]
  exact Runs.done_iff

theorem missing_read (live : s.heap.node a.receiver = some o)
    (absent : find s.heap a = none) :
    Runs sys (readAt a) s (.error .typeError) s := by
  rw [readAt,inspect_iff live,absent]
  exact .done

theorem missing_write (live : s.heap.node a.receiver = some o)
    (absent : find s.heap a = none) :
    Runs sys (writeAt a v) s (.error .typeError) s := by
  rw [writeAt,inspect_iff live,absent]
  exact .done

theorem read_field (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.field x)) :
    Runs sys (readAt a) s (.ok x) s := by
  rw [readAt,inspect_iff live,found]
  exact .done

theorem write_field (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.field x)) (v : Val) :
    Runs sys (writeAt a v) s (.ok v) {s with heap := put s.heap a (.field v)} := by
  rw [writeAt,inspect_iff live,found]
  exact .write .done

theorem read_method (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.method f)) :
    Runs sys (readAt a) s (.ok (.object f)) s := by
  rw [readAt,inspect_iff live,found]
  exact .done

theorem method_readonly (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.method f)) (v : Val) :
    Runs sys (writeAt a v) s (.error .typeError) s := by
  rw [writeAt,inspect_iff live,found]
  exact .done

theorem getter_iff (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.accessor (some g) other)) :
    Runs sys (readAt a) s out t ↔
      Runs sys (.send (.invoke g (.object a.receiver) [])) s out t := by
  rw [readAt,inspect_iff live,found]

theorem setter_iff (live : s.heap.node a.receiver = some o)
    (found : find s.heap a = some (.accessor other (some f))) :
    Runs sys (writeAt a v) s out t ↔
      ∃ r, Runs sys (.send (.invoke f (.object a.receiver) [v])) s r t ∧
        r.map (fun _ => v) = out := by
  rw [writeAt,inspect_iff live,found]
  change Runs sys (Act.bind (.send (.invoke f (.object a.receiver) [v])) _) _ _ _ ↔ _
  rw [Act.bind,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,ran,tail⟩
    cases r <;> obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail <;> exact ⟨_,ran,rfl⟩
  · rintro ⟨r,ran,rfl⟩
    cases r <;> exact ⟨_,_,ran,.done⟩

end JsProof.Flow.Brand
