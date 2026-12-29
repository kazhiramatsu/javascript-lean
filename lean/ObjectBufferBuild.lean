import ObjectBufferBuildIndex

/-!
Distinguish no applicable model, the error from a rejected allocation, and a
language-level exception prior to any allocation. The initial byte count is used
for AB and the reserved size for growable SAB.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Build
open JsProof.Values

structure Fresh where
  id : ObjectId
  parent : ObjectId
  slots : Slots
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A resource answer is separate from the language-level index check. -/
abbrev Host := Bool → Nat → Option Nat → Option Bool

def bounded : Host :=
  fun _ n m => if m.getD n ≤ 65536 then some true else none

def requested (shared : Bool) (n : Nat) (m : Option Nat) :=
  if shared then m.getD n else n

def allocate (host : Host) (s : Bool) (n : Nat) (m : Option Nat)
    (parent : ObjectId) (h : State) : Option (Step Fresh) :=
  let (id,t) := h.allocate {prototype := some parent}
  let u := mark t (.allocate (requested s n m) m)
  match host s n m with
  | none => none
  | some false => some (.error .range,u)
  | some true => (Slots.create s n m).map fun slots => (.ok ⟨id,parent,slots⟩,u)

def choose (host : Host) (r : Request) (n : Nat) (m : Option Nat) (h : State) :=
  if n ≤ m.getD n then
    next (prototype r h) (allocate host r.shared n m)
  else some (.error .range,h)

def create (host : Host) (r : Request) : Option (Step Fresh) :=
  let h := setup r
  if r.target = .absent then some (.error .type,h)
  else next (convert r (r.length.value 0) h) fun n t =>
    next (maxOption r t) (choose host r n)

inductive Chosen (host : Host) (r : Request) (n : Nat) (m : Option Nat) (h : State) :
    Step Fresh → Prop where
  | incompatible : ¬ n ≤ m.getD n → Chosen host r n m h (.error .range,h)
  | allowed : n ≤ m.getD n → Then (Selected r h)
      (fun parent t out => allocate host r.shared n m parent t = some out) out →
      Chosen host r n m h out

theorem choose_iff : choose host r n m h = some out ↔ Chosen host r n m h out := by
  constructor
  · intro done
    unfold choose at done
    split at done
    · rename_i fit
      exact .allowed fit ((then_iff (fun _ => prototype_iff) (fun _ _ _ => Iff.rfl)).mp done)
    · rename_i unfit
      cases done
      exact .incompatible unfit
  · intro ok
    cases ok with
    | incompatible no => rw [choose,ite_eq_right no]
    | allowed yes made =>
      rw [choose,ite_eq_left yes]
      exact (then_iff (fun _ => prototype_iff) (fun _ _ _ => Iff.rfl)).mpr made

inductive Created (host : Host) (r : Request) : Step Fresh → Prop where
  | absent : r.target = .absent → Created host r (.error .type,setup r)
  | present : r.target ≠ .absent → Then (Converted r (r.length.value 0) (setup r))
      (fun n h => Then (CheckedMax r h) (fun m h => Chosen host r n m h)) out → Created host r out

theorem create_iff : create host r = some out ↔ Created host r out := by
  constructor
  · intro done
    unfold create at done
    dsimp only at done
    split at done
    · rename_i gone
      cases done; exact .absent gone
    · rename_i available
      apply Created.present available
      exact (then_iff (fun _ => convert_iff)
        (fun _ _ _ => then_iff (fun _ => max_iff) (fun _ _ _ => choose_iff))).mp done
  · intro yes
    cases yes with
    | absent no => simp only [create,ite_eq_left no]
    | present ok next =>
      simp only [create,ite_eq_right ok]
      exact (then_iff (fun _ => convert_iff)
        (fun _ _ _ => then_iff (fun _ => max_iff) (fun _ _ _ => choose_iff))).mpr next

theorem Created.unique {host r a b} (left : Created host r a) (right : Created host r b) : a = b :=
  Option.some.inj ((create_iff.mpr left).symm.trans (create_iff.mpr right))

private theorem mapped {a : Option α} {f : α → β} {b} (eq : a.map f = some b) :
    ∃ x, a = some x ∧ f x = b := by
  cases a with
  | none => cases eq
  | some x => exact ⟨x,rfl,Option.some.inj eq⟩

theorem Created.success {host r x t} (completed : Created host r (.ok x,t)) :
    ∃ n h m h' proto u, Converted r (r.length.value 0) (setup r) (.ok n,h) ∧
    CheckedMax r h (.ok m,h') ∧ n ≤ m.getD n ∧ Selected r h' (.ok proto,u) ∧
    host r.shared n m = some true ∧ Slots.create r.shared n m = some x.slots ∧
    x.id = u.nodes.length ∧ x.parent = proto ∧
    t.extra = u.extra ++ [.allocate (requested r.shared n m) m] := by
  cases completed with
  | present _ steps =>
    cases steps with
    | resumed length tail =>
      cases tail with
      | resumed maximum last =>
        cases last with
        | allowed ok allocated =>
          cases allocated with
          | resumed proto made =>
            unfold allocate at made
            dsimp only at made
            split at made
            · cases made
            · cases made
            · rename_i yes
              obtain ⟨slots,equal,eq⟩ := mapped made
              cases eq
              exact ⟨_,_,_,_,_,_,length,maximum,ok,proto,yes,equal,rfl,rfl,rfl⟩

theorem skipped (host : Host) (r : Request) (yes : r.target = .absent) :
    create host r = some (.error .type,setup r) := create_iff.mpr (.absent yes)

theorem before_prototype (host : Host) (r : Request) (n m : Nat) (h : State) (bad : m < n) :
    choose host r n (some m) h = some (.error .range,h) :=
  choose_iff.mpr (.incompatible (Nat.not_le_of_lt bad))

theorem before_allocation (host : Host) (r : Request) (n : Nat) (m : Option Nat) (h : State)
    (fit : n ≤ m.getD n) (failed : Selected r h (.error e,t)) :
    choose host r n m h = some (.error e,t) :=
  choose_iff.mpr (.allowed fit (.failed failed))

end JsProof.Objects.Buffers.Build
