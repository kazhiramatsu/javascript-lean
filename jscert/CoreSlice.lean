import ObjectRules

namespace JsProof.CoreSlice
open Objects
variable {S : Type}

inductive Cmd where
  | read (base : ObjectId) (key : Key) (recv : Objects.Value)
  | protect (body cleanup : Cmd)

abbrev Ans (S : Type) := Outcome S Objects.Value

inductive Resume (saved : Objects.Completion Objects.Value) : Ans S → Ans S → Prop where
  | keep : Resume saved (.normal v,h) (saved,h)
  | replace : Resume saved (.throwValue e,h) (.throwValue e,h)
  | error : Resume saved (.typeError,h) (.typeError,h)

inductive Eval (call : Calls S) : Heap S → Cmd → Ans S → Prop where
  | get : Objects.Get call h i k r h.nodes.length t → Eval call h (.read i k r) t
  | protect : Eval call h b (c,h₁) → Eval call h₁ f q → Resume c q t →
      Eval call h (.protect b f) t

inductive Report (S : Type) where
  | timeout
  | blocked
  | done (ans : Ans S)

def resume (c : Objects.Completion Objects.Value) : Ans S → Ans S
  | (.normal _,h) => (c,h)
  | (.throwValue e,h) => (.throwValue e,h)
  | (.typeError,h) => (.typeError,h)

theorem resume_iff (c : Objects.Completion Objects.Value) (q t : Ans S) :
    resume c q = t ↔ Resume c q t := by
  constructor
  · rintro rfl
    rcases q with ⟨_ | _ | _,h⟩
    · exact .keep
    · exact .error
    · exact .replace
  · intro p; cases p <;> rfl

def run (call : Calls S) : Nat → Heap S → Cmd → Report S
  | 0, _, _ => .timeout
  | _+1, h, .read i k r =>
    match Objects.get call h i k r h.nodes.length with
    | some t => .done t
    | none => .blocked
  | n+1, h, .protect b f =>
    match run call n h b with
    | .done (c,h₁) =>
      match run call n h₁ f with
      | .done q => .done (resume c q)
      | .timeout => .timeout
      | .blocked => .blocked
    | .timeout => .timeout
    | .blocked => .blocked

variable {call : Calls S} {h : Heap S} {a : Cmd} {t : Ans S}

theorem sound {n} (ok : run call n h a = .done t) : Eval call h a t := by
  induction n generalizing a h t with
  | zero => simp [run] at ok
  | succ n ih =>
    cases a with
    | read i k r =>
      simp only [run] at ok
      split at ok
      · cases ok; exact .get (Objects.get_iff.mpr (by assumption))
      · contradiction
    | protect b f =>
      simp only [run] at ok
      split at ok
      · rename_i c h₁ hb
        split at ok
        · rename_i q hf
          exact .protect (ih hb) (ih hf) ((resume_iff c q t).mp (Report.done.inj ok))
        · contradiction
        · contradiction
      · contradiction
      · contradiction

theorem enough (p : Eval call h a t) :
    ∃ k, ∀ n ≥ k, run call n h a = .done t := by
  induction p with
  | get g =>
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    · simp [run, Objects.get_iff.mp g]
  | protect _ _ r ih₁ ih₂ =>
    obtain ⟨i,hi⟩ := ih₁
    obtain ⟨j,hj⟩ := ih₂
    refine ⟨max i j + 1,?_⟩
    rintro (_|n) hn
    · omega
    · simp [run,hi n (by omega),hj n (by omega),(resume_iff ..).mpr r]

theorem exact_iff : Eval call h a t ↔ ∃ n, run call n h a = .done t := by
  constructor
  · intro p
    obtain ⟨k,q⟩ := enough p
    exact ⟨k,q k (Nat.le_refl k)⟩
  · rintro ⟨_,q⟩; exact sound q

theorem unique {u} (p : Eval call h a t) (q : Eval call h a u) : t = u := by
  obtain ⟨i,f⟩ := enough p
  obtain ⟨j,g⟩ := enough q
  exact Report.done.inj ((f (max i j) (by omega)).symm.trans (g _ (by omega)))

end JsProof.CoreSlice

namespace JsProof.CoreSlice.Examples
open Objects
def key : Key := .string []
def heap : Heap Nat :=
  ⟨[ { prototype := some 1 },
     { properties := [(key,.accessor (some 2) none true true)] },
     {} ],0⟩
def cb : Calls Nat := fun id recv args h =>
  if id == 2 && recv == .object 0 && args.isEmpty then
    let t := {h with extra := h.extra + 1}
    if h.extra == 0 then (.throwValue (.primitive (.flag false)), t)
    else (.normal .undef,t)
  else (.typeError,h)
def read : Cmd := .read 0 key (.object 0)
example : run cb 1 heap (.protect read read) = .timeout := by rfl
example : run cb 1 heap (.read 8 key (.object 0)) = .blocked := by rfl
example : Eval cb heap (.protect read read)
    (.throwValue (.primitive (.flag false)),{heap with extra := 2}) :=
  sound (n := 2) (by rfl)
example : Eval cb heap (.protect read (.read 0 key (.object 1)))
    (.typeError,{heap with extra := 1}) :=
  sound (n := 2) (by rfl)
end JsProof.CoreSlice.Examples
#print axioms JsProof.CoreSlice.sound
#print axioms JsProof.CoreSlice.enough
#print axioms JsProof.CoreSlice.exact_iff
#print axioms JsProof.CoreSlice.unique

namespace JsProof.CoreSlice.Overlap
-- A projection of stat_try_1 with no catch and a throwing finalizer.
inductive Possible (saved cleanup : Nat) : Nat → Prop where
  | escape : Possible saved cleanup saved
  | viaFinally : Possible saved cleanup cleanup

theorem conflict :
    ∃ a b, Possible 1 2 a ∧ Possible 1 2 b ∧ a ≠ b :=
  ⟨1,2,.escape,.viaFinally,by decide⟩

theorem forced {S : Type} (c : Objects.Completion Objects.Value)
    (v : Objects.Value) (h : Objects.Heap S) {t : Ans S}
    (p : Resume c (.throwValue v,h) t) : t = (.throwValue v,h) := by
  cases p; rfl
end JsProof.CoreSlice.Overlap
#print axioms JsProof.CoreSlice.Overlap.conflict
#print axioms JsProof.CoreSlice.Overlap.forced
