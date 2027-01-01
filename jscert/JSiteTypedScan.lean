import JSiteTypedLayout

/-!
The recursive variable collector traverses syntax, including pairs and
option wrappers. An item bearing a declaration label must store its
identifier in the corresponding position. The two function boundaries
stop collection, even when their statements contain nested declarations.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3100000
set_option Elab.async false
set_option backward.match.sparseCases false

def Textual (x : T) := ∃ u, x = units u

def Names (xs : List T) := ∀ x ∈ xs, Textual x

def Params (x : T) := ∃ xs, x = ls xs ∧ Names xs

def Rows (x : T) := ∃ xs, x = ls xs ∧ ∀ y ∈ xs, ∃ u rest, y = pair (units u) rest

/-- A nonempty ordinary syntax node cannot be an intermediate control
with an outcome slot or the intermediate environment write.
The four tagged binder forms have dedicated cases. -/
def Plain (k : String) :=
  !["stat_var_decl","stat_for_var","stat_for_in_var","stat_switch",
     "spec_env_record_delete_binding_1"].contains k &&
    (outPositions.find? (fun p => p.1 == k)).isNone

inductive Scanned : T → Prop where
  | atom (k : String) : Scanned (Concrete.atom k)
  | value (v : Objects.Value) : Scanned (.val v)
  | stop (p source : T) : Scanned (.node "funcbody_intro" [p,source])
  | function (n ps b : T) : Scanned (.node "element_func_decl" [n,ps,b])
  | plain {k : String} {xs} : Plain k = true → (∀ y ∈ xs, Scanned y) → Scanned (.node k xs)
  | declare {x} : Rows x → Scanned (.node "stat_var_decl" [x])
  | forVar {l x a b s} : Rows x → Scanned l → Scanned x → Scanned a → Scanned b → Scanned s →
      Scanned (.node "stat_for_var" [l,x,a,b,s])
  | forIn {l x a e s} : Textual x → Scanned l → Scanned a → Scanned e → Scanned s →
      Scanned (.node "stat_for_in_var" [l,x,a,e,s])
  | switch {ls' e b} : (∀ x ∈ ls', Scanned x) → Scanned e → Scanned b →
      Scanned (.node "stat_switch" [ls ls',e,b])

variable {x y : T} {xs ys : List T}

theorem Textual.scanned (h : Textual x) : Scanned x := by
  obtain ⟨u,rfl⟩ := h
  exact .value _

theorem Scanned.list (h : ∀ x ∈ xs, Scanned x) : Scanned (ls xs) := .plain rfl h

theorem Scanned.paired (a : Scanned x) (b : Scanned y) : Scanned (pair x y) := by
  apply Scanned.plain rfl
  intro v mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact a
  · cases List.mem_singleton.mp mem
    exact b

theorem Scanned.single {k : String} (plain : Plain k = true) (h : Scanned x) :
    Scanned (.node k [x]) := by
  apply Scanned.plain plain
  intro v mem
  cases List.mem_singleton.mp mem
  exact h

theorem Rows.names (h : Rows x) : Names (x.args.map (·.atN 0)) := by
  obtain ⟨xs,rfl,all⟩ := h
  intro v mem
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,_,rfl⟩ := all p hit
  exact ⟨u,rfl⟩

theorem Names.join (a : Names xs) (b : Names ys) : Names (xs ++ ys) := by
  intro x mem
  rcases List.mem_append.mp mem with hit|hit
  · exact a x hit
  · exact b x hit

theorem Names.add (a : Textual x) (b : Names xs) : Names (x :: xs) := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl|hit
  · exact a
  · exact b v hit

theorem Names.none : Names [] := fun _ mem => nomatch mem

theorem Names.children (h : ∀ y ∈ xs, Names (collectVars y)) :
    Names (xs.flatMap collectVars) := by
  intro v mem
  obtain ⟨y,hit,seen⟩ := List.mem_flatMap.mp mem
  exact h y hit v seen

theorem Scanned.collect (h : Scanned x) : Names (collectVars x) := by
  induction h with
  | atom k =>
    unfold Concrete.atom
    rw [collectVars.eq_def]
    dsimp only
    split <;> first | exact Names.none | contradiction
  | value | stop | function => rw [collectVars.eq_def]; exact Names.none
  | @plain k xs ordinary _ ih =>
    rw [collectVars.eq_def]
    dsimp only
    split <;> first | exact Names.none | exact Names.children ih | cases ordinary
  | declare rows => rw [collectVars.eq_def]; exact rows.names
  | forVar rows _ _ _ _ _ l v a b s =>
    rw [collectVars.eq_def]
    exact rows.names.join (l.join (v.join (a.join (b.join (s.join Names.none)))))
  | @forIn l x _ _ _ name _ _ _ _ hl ha he hs =>
    obtain ⟨u,rfl⟩ := name
    rw [collectVars.eq_def]
    have unit : Names (collectVars (units u)) := by
      unfold units
      rw [collectVars.eq_def]
      exact Names.none
    exact Names.add ⟨u,rfl⟩ (hl.join (unit.join (ha.join (he.join (hs.join Names.none)))))
  | @switch labels _ _ _ _ _ labs e b =>
    have children : Names (collectVars (ls labels)) := by
      unfold ls
      rw [collectVars.eq_def]
      exact Names.children labs
    rw [collectVars.eq_def]
    exact children.join (e.join (b.join Names.none))

end JsProof.JSCert.Typed.Stored
