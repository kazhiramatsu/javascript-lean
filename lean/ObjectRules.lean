import ObjectAccess

/- Independent search and descriptor rules for the ordinary-object
   fragment. A receiver may be completely unrelated to the initial target.
   Primitive receivers can reach an inherited setter but cannot receive
   a new data property. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects

variable {S : Type}

inductive Search (h : Heap S) : ObjectId → Key → Nat → Option Found → Prop where
  | own : h.node i = some o → o.own k = some d → Search h i k (n+1) (some ⟨i,d⟩)
  | missing : h.node i = some o → o.own k = none → o.prototype = none →
      Search h i k (n+1) none
  | parent : h.node i = some o → o.own k = none → o.prototype = some j →
      Search h j k n hit → Search h i k (n+1) hit

inductive Read (call : Calls S) (h : Heap S) (this : Value) :
    Option Descriptor → Outcome S Value → Prop where
  | absent : Read call h this none (.normal .undef,h)
  | data : Read call h this (some (.data v w e c)) (.normal v,h)
  | missing : Read call h this (some (.accessor none s e c)) (.normal .undef,h)
  | getter : Read call h this (some (.accessor (some g) s e c)) (call g this [] h)

inductive WriteData (h : Heap S) (k : Key) (v : Value) :
    Value → Outcome S Bool → Prop where
  | primitive : WriteData h k v (.primitive p) (.normal false,h)
  | symbol : WriteData h k v (.symbol s) (.normal false,h)
  | accessor : h.node i = some o → o.own k = some (.accessor g s e c) →
      WriteData h k v (.object i) (.normal false,h)
  | readonly : h.node i = some o → o.own k = some (.data old false e c) →
      WriteData h k v (.object i) (.normal false,h)
  | closed : h.node i = some o → o.own k = none → o.extensible = false →
      WriteData h k v (.object i) (.normal false,h)
  | replace : h.node i = some o → o.own k = some (.data old true e c) →
      WriteData h k v (.object i) (.normal true,h.setNode i (o.put k (.data v true e c)))
  | create : h.node i = some o → o.own k = none → o.extensible = true →
      WriteData h k v (.object i) (.normal true,h.setNode i (o.put k (.fresh v)))

inductive Write (call : Calls S) (h : Heap S) (k : Key) (v this : Value) :
    Option Descriptor → Outcome S Bool → Prop where
  | absent : WriteData h k v this result → Write call h k v this none result
  | data : WriteData h k v this result →
      Write call h k v this (some (.data old true e c)) result
  | readonly : Write call h k v this (some (.data old false e c)) (.normal false,h)
  | missing : Write call h k v this (some (.accessor g none e c)) (.normal false,h)
  | setter : Write call h k v this (some (.accessor g (some s) e c))
      (Outcome.map (fun _ => true) (call s this [v] h))

def Get (call : Calls S) (h : Heap S) (base : ObjectId) (key : Key) (receiver : Value)
    (fuel : Nat) (out : Outcome S Value) : Prop :=
  ∃ hit, Search h base key fuel hit ∧ Read call h receiver (hit.map Found.descriptor) out

def Set (call : Calls S) (h : Heap S) (base : ObjectId) (key : Key) (value receiver : Value)
    (fuel : Nat) (out : Outcome S Bool) : Prop :=
  ∃ hit, Search h base key fuel hit ∧ Write call h key value receiver (hit.map Found.descriptor) out

variable {h : Heap S} {call : Calls S} {base : ObjectId} {key : Key} {value receiver : Value}
  {fuel more : Nat} {hit : Option Found} {d : Option Descriptor}
  {r : Outcome S Value} {w : Outcome S Bool}

theorem Search.run (s : Search h base key fuel hit) : search h base key fuel = some hit := by
  induction s with
  | own node own => simp only [search,node,own]
  | missing node own last => simp only [search,node,own,last]
  | parent node own next _ ih => simp only [search,node,own,next,ih]

theorem search_iff : Search h base key fuel hit ↔ search h base key fuel = some hit := by
  refine ⟨Search.run,?_⟩
  intro eq
  induction fuel generalizing base with
  | zero => cases eq
  | succ n ih =>
    rw [search] at eq
    cases node : h.node base with
    | none => rw [node] at eq; cases eq
    | some o =>
      simp only [node] at eq
      cases own : o.own key with
      | some d => rw [own] at eq; cases eq; exact .own node own
      | none =>
        simp only [own] at eq
        cases proto : o.prototype with
        | none => rw [proto] at eq; cases eq; exact .missing node own proto
        | some j => rw [proto] at eq; exact .parent node own proto (ih eq)

theorem Search.pad (s : Search h base key fuel hit) (extra : Nat) :
    Search h base key (fuel+extra) hit := by
  induction s with
  | own node own => rw [Nat.succ_add]; exact .own node own
  | missing node own last => rw [Nat.succ_add]; exact .missing node own last
  | parent node own next _ ih => rw [Nat.succ_add]; exact .parent node own next ih

theorem Search.mono (s : Search h base key fuel hit) (enough : fuel ≤ more) :
    Search h base key more hit := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le enough
  exact s.pad n

theorem Search.deterministic {other : Option Found} (a : Search h base key fuel hit)
    (b : Search h base key more other) : hit = other :=
  Option.some.inj (((a.pad more).run).symm.trans (b.mono (Nat.le_add_left _ _)).run)

theorem Search.owner {id desc} (s : Search h base key fuel (some ⟨id,desc⟩)) :
    ∃ o, h.node id = some o ∧ o.own key = some desc := by
  generalize eq : some (Found.mk id desc) = hit at s
  induction s with
  | own node own => cases eq; exact ⟨_,node,own⟩
  | missing => cases eq
  | parent _ _ _ _ ih => exact ih eq

theorem read_iff : Read call h receiver d r ↔ readDescriptor call h receiver d = r := by
  constructor
  · intro step; cases step <;> rfl
  · intro eq
    subst r
    cases d with
    | none => exact .absent
    | some desc =>
      cases desc with
      | data => exact .data
      | accessor g =>
        cases g with
        | none => exact .missing
        | some => exact .getter

theorem writeData_iff : WriteData h key value receiver w ↔
    writeData h key value receiver = some w := by
  constructor
  · intro step
    cases step with
    | primitive | symbol => rfl
    | accessor node own | readonly node own | replace node own =>
      simp only [writeData,node,Object.replacement,own]
    | closed node own ext | create node own ext =>
      simp only [writeData,node,Object.replacement,own,ext,Bool.false_eq_true,ite_false,ite_true]
  · intro eq
    cases receiver with
    | primitive => cases eq; exact .primitive
    | symbol => cases eq; exact .symbol
    | object i =>
      rw [writeData] at eq
      cases node : h.node i with
      | none => rw [node] at eq; cases eq
      | some o =>
        simp only [node,Object.replacement] at eq
        cases own : o.own key with
        | none =>
          cases ext : o.extensible with
          | false => rw [own,ext] at eq; cases eq; exact .closed node own ext
          | true => rw [own,ext] at eq; cases eq; exact .create node own ext
        | some desc =>
          cases desc with
          | accessor => rw [own] at eq; cases eq; exact .accessor node own
          | data _ writable =>
            cases writable with
            | false => rw [own] at eq; cases eq; exact .readonly node own
            | true => rw [own] at eq; cases eq; exact .replace node own

theorem write_iff : Write call h key value receiver d w ↔
    writeDescriptor call h key value receiver d = some w := by
  constructor
  · intro step
    cases step with
    | data s | absent s => exact writeData_iff.mp s
    | _ => rfl
  · intro eq
    cases d with
    | none => exact .absent (writeData_iff.mpr eq)
    | some desc =>
      cases desc with
      | data _ writable =>
        cases writable with
        | false => cases eq; exact .readonly
        | true => exact .data (writeData_iff.mpr eq)
      | accessor _ setter =>
        cases setter with
        | none => cases eq; exact .missing
        | some => cases eq; exact .setter

theorem get_iff : Get call h base key receiver fuel r ↔
    get call h base key receiver fuel = some r := by
  constructor
  · rintro ⟨found,s,read⟩
    rw [get,s.run,Option.map_some,read_iff.mp read]
  · intro eq
    rw [get] at eq
    cases s : search h base key fuel with
    | none => rw [s] at eq; cases eq
    | some found =>
      rw [s] at eq
      exact ⟨found,search_iff.mpr s,read_iff.mpr (Option.some.inj eq)⟩

theorem set_iff : Set call h base key value receiver fuel w ↔
    set call h base key value receiver fuel = some w := by
  constructor
  · rintro ⟨found,s,write⟩
    rw [set,s.run]
    exact write_iff.mp write
  · intro eq
    rw [set] at eq
    cases s : search h base key fuel with
    | none => rw [s] at eq; cases eq
    | some found =>
      rw [s] at eq
      exact ⟨found,search_iff.mpr s,write_iff.mpr eq⟩

theorem Get.mono (g : Get call h base key receiver fuel r) (enough : fuel ≤ more) :
    Get call h base key receiver more r := by
  obtain ⟨_,s,read⟩ := g
  exact ⟨_,s.mono enough,read⟩

theorem Set.mono (s : Set call h base key value receiver fuel w) (enough : fuel ≤ more) :
    Set call h base key value receiver more w := by
  obtain ⟨_,found,write⟩ := s
  exact ⟨_,found.mono enough,write⟩

theorem Get.deterministic {other} (a : Get call h base key receiver fuel r)
    (b : Get call h base key receiver more other) : r = other :=
  Option.some.inj ((get_iff.mp (a.mono (Nat.le_add_right fuel more))).symm.trans
    (get_iff.mp (b.mono (Nat.le_add_left more fuel))))

theorem Set.deterministic {other} (a : Set call h base key value receiver fuel w)
    (b : Set call h base key value receiver more other) : w = other :=
  Option.some.inj ((set_iff.mp (a.mono (Nat.le_add_right fuel more))).symm.trans
    (set_iff.mp (b.mono (Nat.le_add_left more fuel))))

theorem ordinarySetWithOwnDescriptor {o : Object} (node : h.node base = some o) :
    set call h base key value receiver (fuel+1) =
      setWithOwnDescriptor call h o key value receiver (o.own key) fuel := by
  rw [set,search,node]
  dsimp only
  unfold setWithOwnDescriptor
  cases o.own key <;> cases o.prototype <;> rfl

end JsProof.Objects
