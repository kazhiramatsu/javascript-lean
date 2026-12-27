import ObjectDefineProperty

/-! ObjectDefineProperties, collection phase (§20.1.2.3.1). The source
is an ordinary object after ToObject. Snapshot its keys once, recheck
enumerability in the current heap, and convert descriptors in order.
Conversion can execute getters, change later entries, or terminate early. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

abbrev Entries := List (Key × Fields)
variable {S : Type}

def extract (hooks : Hooks S) (fuel : Nat) (h : Heap S) (src : ObjectId) (k : Key) :
    Option (Outcome S (Option Fields)) :=
  match h.node src with
  | none => none
  | some obj =>
    match obj.own k with
    | none => some (.normal none,h)
    | some d =>
      if d.enumerable then
        let value := readDescriptor hooks.call h (.object src) (some d)
        value.bind fun attr t => (toDescriptor hooks t fuel attr).map (Outcome.map some)
      else some (.normal none,h)

def collect (hooks : Hooks S) (fuel : Nat) (h : Heap S) (src : ObjectId) :
    List Key → Option (Outcome S Entries)
  | [] => some (.normal [],h)
  | k :: ks =>
    match extract hooks fuel h src k with
    | none => none
    | some (.normal none,t) => collect hooks fuel t src ks
    | some (.normal (some d),t) =>
      (collect hooks fuel t src ks).map (Outcome.map fun rest => (k,d) :: rest)
    | some (.typeError,t) => some (.typeError,t)
    | some (.throwValue x,t) => some (.throwValue x,t)

inductive Collects (hooks : Hooks S) (fuel : Nat) (src : ObjectId) :
    Heap S → List Key → Outcome S Entries → Prop where
  | nil : Collects hooks fuel src h [] (.normal [],h)
  | skip : extract hooks fuel h src k = some (.normal none,t) →
      Collects hooks fuel src t ks out → Collects hooks fuel src h (k :: ks) out
  | take : extract hooks fuel h src k = some (.normal (some d),t) →
      Collects hooks fuel src t ks out →
      Collects hooks fuel src h (k :: ks) (Outcome.map (fun rest => (k,d) :: rest) out)
  | invalid : extract hooks fuel h src k = some (.typeError,t) →
      Collects hooks fuel src h (k :: ks) (.typeError,t)
  | abrupt : extract hooks fuel h src k = some (.throwValue x,t) →
      Collects hooks fuel src h (k :: ks) (.throwValue x,t)

variable {hooks : Hooks S} {fuel : Nat} {h t : Heap S} {src : ObjectId} {k : Key}
  {ks : List Key} {fields : Fields} {out : Outcome S Entries} {o : Object}

theorem ignores_absent (node : h.node src = some o) (gone : o.own k = none) :
    extract hooks fuel h src k = some (.normal none,h) := by
  simp only [extract,node,gone]

theorem ignores_hidden {desc : Descriptor} (node : h.node src = some o)
    (own : o.own k = some desc) (hidden : desc.enumerable = false) :
    extract hooks fuel h src k = some (.normal none,h) := by
  simp only [extract,node,own,hidden,Bool.false_eq_true,ite_false]

theorem extracted (success : extract hooks fuel h src k = some (.normal (some fields),t)) :
    ∃ o desc attr mid, h.node src = some o ∧ o.own k = some desc ∧ desc.enumerable = true ∧
      Read hooks.call h (.object src) (some desc) (.normal attr,mid) ∧
      toDescriptor hooks mid fuel attr = some (.normal fields,t) := by
  unfold extract at success
  cases node : h.node src with
  | none => rw [node] at success; cases success
  | some obj =>
    cases own : obj.own k with
    | none => simp only [node,own] at success; cases success
    | some desc =>
      cases seen : desc.enumerable with
      | false =>
        simp only [node,own,seen,Bool.false_eq_true,ite_false] at success
        cases success
      | true =>
        simp only [node,own,seen,ite_true] at success
        cases result : readDescriptor hooks.call h (.object src) (some desc) with
        | mk c mid =>
          rw [result] at success
          cases c with
          | typeError | throwValue => cases success
          | normal attr =>
            change (toDescriptor hooks mid fuel attr).map (Outcome.map some) = _ at success
            cases converted : toDescriptor hooks mid fuel attr with
            | none => rw [converted] at success; cases success
            | some pair =>
              obtain ⟨finished,final⟩ := pair
              rw [converted] at success
              cases finished with
              | typeError | throwValue => cases success
              | normal d =>
                cases success
                exact ⟨obj,desc,attr,mid,rfl,own,seen,read_iff.mpr result,converted⟩

theorem Collects.run (steps : Collects hooks fuel src h ks out) :
    collect hooks fuel h src ks = some out := by
  induction steps with
  | nil => rfl
  | skip missing _ ih => rw [collect,missing]; exact ih
  | take seen _ ih => simp only [collect,seen,ih,Option.map_some]
  | invalid error | abrupt error => rw [collect,error]

theorem collect_iff :
    collect hooks fuel h src ks = some out ↔ Collects hooks fuel src h ks out := by
  refine ⟨?_,Collects.run⟩
  induction ks generalizing h out with
  | nil => intro e; cases e; exact .nil
  | cons k ks ih =>
    rw [collect]
    cases current : extract hooks fuel h src k with
    | none => intro e; cases e
    | some result =>
      obtain ⟨c,t⟩ := result
      cases c with
      | typeError => intro e; cases e; exact .invalid current
      | throwValue => intro e; cases e; exact .abrupt current
      | normal selected =>
        cases selected with
        | none => intro e; exact .skip current (ih e)
        | some d =>
          simp only
          cases rest : collect hooks fuel t src ks with
          | none => intro e; cases e
          | some result => intro e; cases e; exact .take current (ih rest)

theorem Collects.deterministic {other : Outcome S Entries} (a : Collects hooks fuel src h ks out)
    (b : Collects hooks fuel src h ks other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

theorem Collects.order {entries : Entries} (a : Collects hooks fuel src h ks out) :
    out.1 = .normal entries →
    (entries.map Prod.fst).Sublist ks ∧ ∀ pair ∈ entries, pair.2.valid = true := by
  induction a generalizing entries with
  | nil =>
    intro done
    cases done
    exact ⟨.slnil,fun _ bad => by cases bad⟩
  | skip _ _ ih =>
    intro done
    obtain ⟨order,ok⟩ := ih done
    exact ⟨.cons _ order,ok⟩
  | @take h k d t ks res found _ ih =>
    obtain ⟨c,final⟩ := res
    cases c with
    | typeError | throwValue => intro done; cases done
    | normal rest =>
      intro done
      cases done
      obtain ⟨order,ok⟩ := ih (entries := rest) rfl
      obtain ⟨_,_,_,_,_,_,_,_,converted⟩ := extracted found
      refine ⟨.cons_cons _ order,?_⟩
      intro pair present
      rcases List.mem_cons.mp present with rfl | later
      · exact toDescriptor_valid converted
      · exact ok _ later
  | invalid _ | abrupt _ => intro done; cases done

end JsProof.Objects.Properties
