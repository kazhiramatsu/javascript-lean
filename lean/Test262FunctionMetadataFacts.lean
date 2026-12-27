import Test262FunctionMetadata

/-!
Consequences for descriptor identities, name inference and repeat verification.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

theorem explicit_wins (kind : Kind) (x : String) (ps : List Formal) (infer : Bool)
    (hint : Text) (role : Role) :
    (FunctionValue.mk kind (some x) ps infer).title hint role = ascii x := rfl

theorem contextual (kind : Kind) (ps : List Formal) (hint : Text) (role : Role) :
    (FunctionValue.mk kind none ps true).title hint role = role.decorate hint := rfl

theorem comma_suppresses (kind : Kind) (ps : List Formal) (hint : Text) (role : Role) :
    (FunctionValue.mk kind none ps false).title hint role = [] := rfl

theorem targets (kind : Kind) (ps : List Formal) (x y : String) :
    let fn := FunctionValue.mk kind none ps true
    fn.title (Destination.plain x).hint .data = ascii x ∧
    fn.title (Destination.grouped x).hint .data = [] ∧
    fn.title (Destination.property y x).hint .data = [] :=
  ⟨rfl,rfl,rfl⟩

theorem symbol_titles (desc : Option Text) :
    Role.getter.decorate (symbolName desc) = ascii "get " ++ symbolName desc ∧
    Role.setter.decorate (symbolName desc) = ascii "set " ++ symbolName desc ∧
    Role.data.decorate (symbolName desc) = symbolName desc := ⟨rfl,rfl,rfl⟩

theorem absent_vs_empty :
    symbolName none = [] ∧ symbolName (some []) = [91,93] ∧
    symbolName none ≠ symbolName (some []) :=
  ⟨rfl,rfl,fun bad => nomatch bad⟩

/-- Even equal descriptions do not imply equal computed property keys. -/
theorem new_symbol (s : State) (x y : Option Text) :
    (s.symbol x).1 ≠ ((s.symbol x).2.symbol y).1 := by
  intro bad
  have same : s.symbols.length = s.symbols.length + 1 := Objects.Value.symbol.inj bad
  exact Nat.ne_of_lt (Nat.lt_succ_self _) same

/-- No argument after the first initializer changes the length descriptor. -/
theorem length_prefix (f : FunctionValue) (before after : List Formal) (x init)
    (plain : ∀ p ∈ before, p.init = none) (hint : Text) (role : Role) :
    (({f with parameters := before ++ Defaults.Formal.mk x (some init) :: after} : FunctionValue).slots hint role).own
        (key "length") = some (.data (number before.length) false false true) := by
  rw [slots_length]
  change some (Descriptor.data (number (Defaults.arity (before ++ Defaults.Formal.mk x (some init) :: after)))
    false false true) = _
  rw [Defaults.arity_until _ _ _ _ plain]

theorem length_plain (f : FunctionValue) (plain : ∀ p ∈ f.parameters, p.init = none)
    (hint : Text) (role : Role) :
    (f.slots hint role).own (key "length") =
      some (.data (number f.parameters.length) false false true) := by
  rw [slots_length,Defaults.arity_plain _ plain]

theorem Inspected.initial {h i q v after} (ok : Inspected h i q v after) :
    ∃ o, h.node i = some o ∧
      o.own (.string q.label) = some (.data v q.writable q.enumerable q.configurable) := by
  cases ok with
  | metadata _ _ w e c proved =>
    obtain ⟨o,_,_,_,node,own,_⟩ := proved (fun _ _ _ heap => (.typeError,heap))
    rw [w,e,c]
    exact ⟨o,node,own⟩
  | method _ w e c _ proved =>
    obtain ⟨o,_,_,_,node,own,_⟩ := proved (fun _ _ _ heap => (.typeError,heap))
    rw [w,e,c]
    exact ⟨o,node,own⟩

/-- Resolving a different source alias to the same identity cannot make the deleted
own property available for a second descriptor check. -/
theorem Inspected.no_repeat {h i q v after} (first : Inspected h i q v after)
    {r : Request} {u final} (same : r.label = q.label) : ¬ Inspected after i r u final := by
  intro second
  obtain ⟨o,node,gone⟩ := first.deleted
  obtain ⟨other,next,own⟩ := second.initial
  rw [node] at next
  cases next
  rw [same,gone] at own
  cases own

theorem repeat_missing {h i q v after} (first : inspect h i q = some (v,after))
    (r : Request) (same : r.label = q.label) : inspect after i r = none := by
  cases second : inspect after i r with
  | none => rfl
  | some pair =>
    obtain ⟨u,final⟩ := pair
    exact False.elim ((inspected first).no_repeat same (inspected second))
end JsProof.Test262.FunctionMetadata
