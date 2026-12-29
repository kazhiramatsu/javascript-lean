import Test262BoundIntrinsicInstall

/-! Successful array data writes can change the length. Subsequent
observations read the modified heap. Only present own data fields,
the type, and primitive comparisons are exposed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open Objects
open ObjectBox (World)
open DescriptorScripts (V)
open Values (Datum Text)

def field (v : V) (h : World) (k : Text) : Option V := do
  let .object i := v | none
  guard (h.extra.arrays.contains i)
  ObjectBox.own h i (.string k)

def write (v : V) (h : World) (k : Text) (x : Datum) : Option World := do
  let .object i := v | none
  guard (h.extra.arrays.contains i && DescriptorScripts.ordinaryName k &&
    k != Assignments.ascii "length")
  let o ← h.node i
  let (n,w) ← Arrays.lengthOf o
  let (true,after) := Arrays.writeElement o n w (.string k) (.primitive x) | none
  return h.setNode i after

theorem written {v : V} {h t : World} {k : Text} {x : Datum}
    (ok : write v h k x = some t) :
    ∃ i o n w after, v = .object i ∧ h.extra.arrays.contains i = true ∧
      h.node i = some o ∧ Arrays.lengthOf o = some (n,w) ∧
      Arrays.writeElement o n w (.string k) (.primitive x) = (true,after) ∧
      t = h.setNode i after := by
  cases v with
  | object i =>
    obtain ⟨allowed,rest⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨o,node,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨n,w⟩,size,eq⟩ := Assign.bind_some_iff.mp more
    cases effect : Arrays.writeElement o n w (.string k) (.primitive x) with
    | mk b after =>
      dsimp only at eq
      rw [effect] at eq
      cases b <;> cases eq
      exact ⟨i,o,n,w,after,rfl,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1,
        node,size,effect,rfl⟩
  | _ => cases ok

def step (v : V) (h : World) : Action → Option World
  | .same x => do
    guard (Test262.Properties.same v (.primitive x))
    return h
  | .loose x => do
    guard (← ObjectBox.loose h v (.primitive x))
    return h
  | .typeOf x => do
    guard (Test262.Properties.same (ObjectBox.typeof h v) (.primitive x))
    return h
  | .put k x => write v h k x
  | .read k x => do
    guard (Test262.Properties.same (← field v h k) (.primitive x))
    return h

def run (v : V) : World → List Action → Option World
  | h,[] => some h
  | h,x::xs => do run v (← step v h x) xs

inductive Steps (v : V) : World → List Action → World → Prop where
  | nil : Steps v h [] h
  | more : step v h a = some t → Steps v t xs u → Steps v h (a::xs) u

theorem run_iff {v : V} {h t : World} {xs : List Action} :
    run v h xs = some t ↔ Steps v h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more first (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,first,ih.mpr rest⟩

def typeOnly : List Action → Bool
  | [] => true
  | .typeOf _ :: xs => typeOnly xs
  | _ => false

theorem text_irrelevant (s t : Text) (h : World) (xs : List Action) (ok : typeOnly xs = true) :
    run (.primitive (.text s)) h xs = run (.primitive (.text t)) h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | typeOf d =>
      rw [run,run]
      change step (.primitive (.text s)) h (.typeOf d) >>= _ =
        step (.primitive (.text s)) h (.typeOf d) >>= _
      cases step (.primitive (.text s)) h (.typeOf d) with
      | none => rfl
      | some a => exact ih a ok
    | _ => cases ok

end JsProof.Test262.BoundIntrinsic
